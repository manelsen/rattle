const ESUCCESS = 0;
const EBADF = 8;
const ENOTDIR = 54;
const ENOENT = 44;
const EINVAL = 28;
const EISDIR = 31;
const ENOSYS = 52;
const NAMETOOLONG = 37;

const FILETYPE_CHARACTER_DEVICE = 2;
const FILETYPE_DIRECTORY = 3;
const FILETYPE_REGULAR_FILE = 4;

const RIGHTS_ALL = 0x3fffffffn;
const MAX_RANDOM_CHUNK = 65536;

const encoder = new TextEncoder();
const decoder = new TextDecoder();

export class WasiExit extends Error {
  constructor(code) {
    super(`WASI proc_exit(${code})`);
    this.name = "WasiExit";
    this.code = Number(code);
  }
}

function normalizePath(raw) {
  const text = String(raw ?? "").replace(/^\/+/, "");
  const parts = [];
  for (const part of text.split("/")) {
    if (part === "" || part === ".") continue;
    if (part === "..") {
      if (parts.length > 0) parts.pop();
      continue;
    }
    parts.push(part);
  }
  return parts.join("/");
}

function toBytes(value) {
  if (typeof value === "string") return encoder.encode(value);
  if (value instanceof Uint8Array) return value;
  if (ArrayBuffer.isView(value)) {
    return new Uint8Array(value.buffer, value.byteOffset, value.byteLength);
  }
  if (value instanceof ArrayBuffer) return new Uint8Array(value);
  return encoder.encode(String(value ?? ""));
}

function concatChunks(chunks) {
  let total = 0;
  for (const chunk of chunks) total += chunk.length;
  const out = new Uint8Array(total);
  let offset = 0;
  for (const chunk of chunks) {
    out.set(chunk, offset);
    offset += chunk.length;
  }
  return out;
}

function hashPath(path) {
  let hash = 2166136261 >>> 0;
  for (let i = 0; i < path.length; i++) {
    hash ^= path.charCodeAt(i);
    hash = Math.imul(hash, 16777619) >>> 0;
  }
  return hash + 1;
}

function nowMs() {
  if (globalThis.performance && typeof globalThis.performance.now === "function") {
    return globalThis.performance.now();
  }
  return Date.now();
}

export function createMemoryWasi({ args = [], files = {}, env = {} } = {}) {
  let memory = null;

  const argStrings = Array.from(args, (arg) => String(arg));
  const argBytes = argStrings.map((arg) => encoder.encode(arg));
  const envEntries = env instanceof Map ? Array.from(env.entries()) : Object.entries(env);
  const envStrings = envEntries.map(([key, value]) => `${key}=${value}`);
  const envBytes = envStrings.map((entry) => encoder.encode(entry));

  const fileMap = new Map();
  for (const [key, value] of Object.entries(files)) {
    fileMap.set(normalizePath(key), toBytes(value));
  }

  const fds = new Map();
  fds.set(3, { type: "dir", path: "", preopen: true });
  let nextFd = 4;

  const stdoutChunks = [];
  const stderrChunks = [];

  function bindMemory(mem) {
    memory = mem;
  }

  function views() {
    if (!memory) throw new Error("WASI memory not bound");
    const buffer = memory.buffer;
    return { view: new DataView(buffer), bytes: new Uint8Array(buffer) };
  }

  function isDirPath(path) {
    if (path === "") return true;
    const prefix = `${path}/`;
    for (const key of fileMap.keys()) {
      if (key.startsWith(prefix)) return true;
    }
    return false;
  }

  function isFdDirectory(fd) {
    if (fd === 3) return fds.has(3);
    const rec = fds.get(fd);
    return Boolean(rec && rec.type === "dir");
  }

  function dirEntries(dirPath) {
    const prefix = dirPath === "" ? "" : `${dirPath}/`;
    const entries = new Map();
    for (const key of fileMap.keys()) {
      if (!key.startsWith(prefix)) continue;
      const rest = key.slice(prefix.length);
      if (!rest) continue;
      const slash = rest.indexOf("/");
      if (slash === -1) entries.set(rest, FILETYPE_REGULAR_FILE);
      else entries.set(rest.slice(0, slash), FILETYPE_DIRECTORY);
    }
    return Array.from(entries.entries())
      .sort((a, b) => (a[0] < b[0] ? -1 : a[0] > b[0] ? 1 : 0))
      .map(([name, filetype], index) => ({
        name,
        filetype,
        ino: hashPath(prefix + name),
        index,
      }));
  }

  function writeFilestat(view, bytes, ptr, { ino, filetype, size, nlink = 1 }) {
    bytes.fill(0, ptr, ptr + 64);
    const time = BigInt(Date.now()) * 1000000n;
    view.setBigUint64(ptr + 0, 0n, true);
    view.setBigUint64(ptr + 8, BigInt(ino), true);
    view.setUint8(ptr + 16, filetype);
    view.setBigUint64(ptr + 24, BigInt(nlink), true);
    view.setBigUint64(ptr + 32, BigInt(size), true);
    view.setBigUint64(ptr + 40, time, true);
    view.setBigUint64(ptr + 48, time, true);
    view.setBigUint64(ptr + 56, time, true);
  }

  function args_sizes_get(argcPtr, bufSizePtr) {
    const { view } = views();
    let total = 0;
    for (const bytes of argBytes) total += bytes.length + 1;
    view.setUint32(argcPtr, argBytes.length, true);
    view.setUint32(bufSizePtr, total, true);
    return ESUCCESS;
  }

  function args_get(argvPtr, argvBufPtr) {
    const { view, bytes } = views();
    let offset = argvBufPtr;
    for (let i = 0; i < argBytes.length; i++) {
      const encoded = argBytes[i];
      view.setUint32(argvPtr + i * 4, offset, true);
      bytes.set(encoded, offset);
      bytes[offset + encoded.length] = 0;
      offset += encoded.length + 1;
    }
    return ESUCCESS;
  }

  function environ_sizes_get(countPtr, bufSizePtr) {
    const { view } = views();
    let total = 0;
    for (const bytes of envBytes) total += bytes.length + 1;
    view.setUint32(countPtr, envBytes.length, true);
    view.setUint32(bufSizePtr, total, true);
    return ESUCCESS;
  }

  function environ_get(environPtr, environBufPtr) {
    const { view, bytes } = views();
    let offset = environBufPtr;
    for (let i = 0; i < envBytes.length; i++) {
      const encoded = envBytes[i];
      view.setUint32(environPtr + i * 4, offset, true);
      bytes.set(encoded, offset);
      bytes[offset + encoded.length] = 0;
      offset += encoded.length + 1;
    }
    return ESUCCESS;
  }

  function random_get(bufPtr, bufLen) {
    const { bytes } = views();
    let offset = 0;
    const cryptoObj = globalThis.crypto;
    while (offset < bufLen) {
      const chunkLen = Math.min(MAX_RANDOM_CHUNK, bufLen - offset);
      const target = bytes.subarray(bufPtr + offset, bufPtr + offset + chunkLen);
      if (cryptoObj && typeof cryptoObj.getRandomValues === "function") {
        cryptoObj.getRandomValues(target);
      } else {
        for (let i = 0; i < target.length; i++) target[i] = Math.floor(Math.random() * 256);
      }
      offset += chunkLen;
    }
    return ESUCCESS;
  }

  function clock_time_get(clockId, _precision, timePtr) {
    const { view } = views();
    let ns;
    if (clockId === 0) {
      ns = BigInt(Date.now()) * 1000000n;
    } else {
      const reading =
        globalThis.performance && typeof globalThis.performance.now === "function"
          ? globalThis.performance.now()
          : Date.now();
      ns = BigInt(Math.round(reading * 1000000));
    }
    view.setBigUint64(timePtr, ns, true);
    return ESUCCESS;
  }

  function fd_prestat_get(fd, bufPtr) {
    if (fd !== 3 || !fds.has(3)) return EBADF;
    const { view, bytes } = views();
    bytes.fill(0, bufPtr, bufPtr + 8);
    view.setUint8(bufPtr + 0, 0);
    view.setUint32(bufPtr + 4, 1, true);
    return ESUCCESS;
  }

  function fd_prestat_dir_name(fd, pathPtr, pathLen) {
    if (fd !== 3 || !fds.has(3)) return EBADF;
    if (pathLen < 1) return NAMETOOLONG;
    const { bytes } = views();
    bytes[pathPtr] = 0x2f;
    return ESUCCESS;
  }

  function fd_fdstat_get(fd, bufPtr) {
    const { view, bytes } = views();
    let filetype;
    let rightsInheriting = 0n;
    if (fd === 0 || fd === 1 || fd === 2) {
      filetype = FILETYPE_CHARACTER_DEVICE;
    } else if (fd === 3) {
      if (!fds.has(3)) return EBADF;
      filetype = FILETYPE_DIRECTORY;
      rightsInheriting = RIGHTS_ALL;
    } else {
      const rec = fds.get(fd);
      if (!rec) return EBADF;
      filetype = rec.type === "dir" ? FILETYPE_DIRECTORY : FILETYPE_REGULAR_FILE;
      if (rec.type === "dir") rightsInheriting = RIGHTS_ALL;
    }
    bytes.fill(0, bufPtr, bufPtr + 24);
    view.setUint8(bufPtr + 0, filetype);
    view.setUint16(bufPtr + 2, 0, true);
    view.setBigUint64(bufPtr + 8, RIGHTS_ALL, true);
    view.setBigUint64(bufPtr + 16, rightsInheriting, true);
    return ESUCCESS;
  }

  function fd_filestat_get(fd, bufPtr) {
    if (fd === 0 || fd === 1 || fd === 2) {
      const { view, bytes } = views();
      writeFilestat(view, bytes, bufPtr, {
        ino: hashPath(`fd:${fd}`),
        filetype: FILETYPE_CHARACTER_DEVICE,
        size: 0,
      });
      return ESUCCESS;
    }
    let rec;
    if (fd === 3) {
      if (!fds.has(3)) return EBADF;
      rec = fds.get(3);
    } else {
      rec = fds.get(fd);
      if (!rec) return EBADF;
    }
    const { view, bytes } = views();
    const isDir = rec.type === "dir";
    writeFilestat(view, bytes, bufPtr, {
      ino: hashPath(rec.path),
      filetype: isDir ? FILETYPE_DIRECTORY : FILETYPE_REGULAR_FILE,
      size: isDir ? 0 : rec.data.length,
    });
    return ESUCCESS;
  }

  function path_filestat_get(fd, _flags, pathPtr, pathLen, bufPtr) {
    if (!isFdDirectory(fd)) return EBADF;
    const { view, bytes } = views();
    const path = normalizePath(decoder.decode(bytes.subarray(pathPtr, pathPtr + pathLen)));
    if (fileMap.has(path)) {
      const data = fileMap.get(path);
      writeFilestat(view, bytes, bufPtr, {
        ino: hashPath(path),
        filetype: FILETYPE_REGULAR_FILE,
        size: data.length,
      });
      return ESUCCESS;
    }
    if (isDirPath(path)) {
      writeFilestat(view, bytes, bufPtr, {
        ino: hashPath(path),
        filetype: FILETYPE_DIRECTORY,
        size: 0,
      });
      return ESUCCESS;
    }
    return ENOENT;
  }

  function path_open(
    fd,
    _dirflags,
    pathPtr,
    pathLen,
    oflags,
    _rightsBase,
    _rightsInheriting,
    _fdflags,
    outFdPtr,
  ) {
    if (!isFdDirectory(fd)) return EBADF;
    const { view, bytes } = views();
    const path = normalizePath(decoder.decode(bytes.subarray(pathPtr, pathPtr + pathLen)));
    const data = fileMap.get(path);
    if (data) {
      if ((oflags & 2) !== 0) return ENOTDIR;
      const newFd = nextFd++;
      fds.set(newFd, { type: "file", path, data, offset: 0 });
      view.setUint32(outFdPtr, newFd, true);
      return ESUCCESS;
    }
    if (isDirPath(path)) {
      const newFd = nextFd++;
      fds.set(newFd, { type: "dir", path, preopen: false });
      view.setUint32(outFdPtr, newFd, true);
      return ESUCCESS;
    }
    return ENOENT;
  }

  function fd_read(fd, iovsPtr, iovsLen, nreadPtr) {
    if (fd === 0) {
      const { view } = views();
      view.setUint32(nreadPtr, 0, true);
      return ESUCCESS;
    }
    const rec = fds.get(fd);
    if (!rec) return EBADF;
    if (rec.type === "dir") return EISDIR;
    const { view, bytes } = views();
    let total = 0;
    let offset = rec.offset;
    for (let i = 0; i < iovsLen; i++) {
      const iovPtr = iovsPtr + i * 8;
      const bufPtr = view.getUint32(iovPtr, true);
      const bufLen = view.getUint32(iovPtr + 4, true);
      if (bufLen === 0) continue;
      const remaining = rec.data.length - offset;
      if (remaining <= 0) break;
      const count = Math.min(bufLen, remaining);
      bytes.set(rec.data.subarray(offset, offset + count), bufPtr);
      offset += count;
      total += count;
      if (count < bufLen) break;
    }
    rec.offset = offset;
    view.setUint32(nreadPtr, total, true);
    return ESUCCESS;
  }

  function fd_write(fd, iovsPtr, iovsLen, nwrittenPtr) {
    if (fd !== 1 && fd !== 2) return EBADF;
    const { view, bytes } = views();
    const target = fd === 1 ? stdoutChunks : stderrChunks;
    let total = 0;
    for (let i = 0; i < iovsLen; i++) {
      const iovPtr = iovsPtr + i * 8;
      const bufPtr = view.getUint32(iovPtr, true);
      const bufLen = view.getUint32(iovPtr + 4, true);
      if (bufLen === 0) continue;
      target.push(bytes.slice(bufPtr, bufPtr + bufLen));
      total += bufLen;
    }
    view.setUint32(nwrittenPtr, total, true);
    return ESUCCESS;
  }

  function fd_seek(fd, offset, whence, newoffsetPtr) {
    const rec = fds.get(fd);
    if (!rec) return EBADF;
    if (rec.type === "dir") return EISDIR;
    const delta = Number(offset);
    if (!Number.isFinite(delta)) return EINVAL;
    let base;
    if (whence === 0) base = 0;
    else if (whence === 1) base = rec.offset;
    else if (whence === 2) base = rec.data.length;
    else return EINVAL;
    const next = base + delta;
    if (next < 0) return EINVAL;
    rec.offset = next;
    const { view } = views();
    view.setBigUint64(newoffsetPtr, BigInt(Math.trunc(next)), true);
    return ESUCCESS;
  }

  function fd_close(fd) {
    if (fd === 0 || fd === 1 || fd === 2) return ESUCCESS;
    if (fds.has(fd)) {
      fds.delete(fd);
      return ESUCCESS;
    }
    return EBADF;
  }

  function fd_readdir(fd, bufPtr, bufLen, cookie, bufusedPtr) {
    let rec;
    if (fd === 3) {
      if (!fds.has(3)) return EBADF;
      rec = fds.get(3);
    } else {
      rec = fds.get(fd);
      if (!rec) return EBADF;
    }
    if (rec.type !== "dir") return ENOTDIR;
    const { view, bytes } = views();
    const entries = dirEntries(rec.path);
    const start = Math.max(0, Number(cookie) || 0);
    let used = 0;
    for (let i = start; i < entries.length; i++) {
      const entry = entries[i];
      const nameBytes = encoder.encode(entry.name);
      const entrySize = 24 + nameBytes.length;
      if (used + entrySize > bufLen) break;
      const at = bufPtr + used;
      bytes.fill(0, at, at + 24);
      view.setBigUint64(at + 0, BigInt(i + 1), true);
      view.setBigUint64(at + 8, BigInt(entry.ino), true);
      view.setUint32(at + 16, nameBytes.length, true);
      view.setUint8(at + 20, entry.filetype);
      bytes.set(nameBytes, at + 24);
      used += entrySize;
    }
    view.setUint32(bufusedPtr, used, true);
    return ESUCCESS;
  }

  function poll_oneoff(_inPtr, _outPtr, _nsubscriptions, _neventsPtr) {
    return ENOSYS;
  }

  function proc_exit(code) {
    throw new WasiExit(code);
  }

  const api = {
    args_sizes_get,
    args_get,
    environ_sizes_get,
    environ_get,
    random_get,
    clock_time_get,
    fd_prestat_get,
    fd_prestat_dir_name,
    fd_fdstat_get,
    fd_filestat_get,
    path_filestat_get,
    path_open,
    fd_read,
    fd_write,
    fd_seek,
    fd_close,
    fd_readdir,
    poll_oneoff,
    proc_exit,
  };

  Object.defineProperty(api, "imports", {
    get: () => api,
    enumerable: false,
  });
  Object.defineProperty(api, "memory", {
    get: () => memory,
    set: bindMemory,
    enumerable: false,
  });
  Object.defineProperty(api, "stdout", {
    get: () => concatChunks(stdoutChunks),
    enumerable: false,
  });
  Object.defineProperty(api, "stderr", {
    get: () => concatChunks(stderrChunks),
    enumerable: false,
  });
  api.bindMemory = bindMemory;
  api.setMemory = bindMemory;
  api.getStdout = () => concatChunks(stdoutChunks);
  api.getStderr = () => concatChunks(stderrChunks);

  return api;
}

export async function runAnttCore(
  wasmModule,
  { filename = "proof.core.antt", source, extraArgs = [] } = {},
) {
  const cleanFilename = normalizePath(filename);
  const wasi = createMemoryWasi({
    args: ["antt-core", "--kernel", "new", "-j", "1", ...extraArgs, "/" + cleanFilename],
    files: { [cleanFilename]: source },
  });
  const started = nowMs();
  const result = await WebAssembly.instantiate(wasmModule, {
    wasi_snapshot_preview1: wasi.imports,
  });
  const instance = result instanceof WebAssembly.Instance ? result : result.instance;
  wasi.bindMemory(instance.exports.memory);
  let exitCode = 0;
  try {
    instance.exports._start();
  } catch (error) {
    if (error instanceof WasiExit) {
      exitCode = error.code;
    } else {
      throw error;
    }
  }
  const elapsedMs = nowMs() - started;
  const textDecoder = new TextDecoder();
  return {
    exitCode,
    stdout: textDecoder.decode(wasi.getStdout()),
    stderr: textDecoder.decode(wasi.getStderr()),
    elapsedMs,
  };
}
