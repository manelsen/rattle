import { EXAMPLES } from "./checker-examples.js";
import { runAnttCore } from "./wasi-mem.js";

const RAW_BUDGET_BYTES = Math.round(6.5 * 1024 * 1024);

const wasmBadge = document.getElementById("wasm-badge");
const wasmSize = document.getElementById("wasm-size");
const fallbackPanel = document.getElementById("wasm-fallback");
const wasmFileInput = document.getElementById("wasm-file");
const exampleSelect = document.getElementById("example-select");
const checkBtn = document.getElementById("check-btn");
const proofSource = document.getElementById("proof-source");
const resultBanner = document.getElementById("result-banner");
const resultLabel = document.getElementById("result-label");
const resultMeta = document.getElementById("result-meta");
const stdoutPre = document.getElementById("stdout-pre");
const stderrPre = document.getElementById("stderr-pre");

let wasmModule = null;
let currentFilename = EXAMPLES[0]?.filename ?? "proof.core.antt";

function formatMiB(bytes) {
  return `${(bytes / (1024 * 1024)).toFixed(2)} MiB`;
}

function setBadge(kind, text) {
  wasmBadge.className = `badge badge-${kind}`;
  wasmBadge.textContent = text;
}

function setResult(kind, label, meta, stdout, stderr) {
  resultBanner.className = `result-banner result-${kind}`;
  resultLabel.textContent = label;
  resultMeta.textContent = meta;
  stdoutPre.textContent = stdout || "(empty)";
  stderrPre.textContent = stderr || "(empty)";
}

function populateExamples() {
  for (let i = 0; i < EXAMPLES.length; i += 1) {
    const ex = EXAMPLES[i];
    const opt = document.createElement("option");
    opt.value = String(i);
    opt.textContent = ex.label;
    exampleSelect.appendChild(opt);
  }
  if (EXAMPLES.length > 0) {
    currentFilename = EXAMPLES[0].filename;
    proofSource.value = EXAMPLES[0].source;
  }
}

async function compileWasmBytes(bytes, label) {
  const mod = await WebAssembly.compile(bytes);
  wasmModule = mod;
  const over = bytes.byteLength > RAW_BUDGET_BYTES ? " (over raw budget)" : " (within budget)";
  setBadge("ready", `${label} ready`);
  wasmSize.textContent = `Loaded: ${formatMiB(bytes.byteLength)} raw${over} · budget ≤ 6.5 MiB raw / ≤ 2.5 MiB gzipped`;
  fallbackPanel.hidden = true;
  checkBtn.disabled = false;
}

async function loadDefaultWasm() {
  setBadge("loading", "Loading /antt-core.wasm…");
  try {
    const res = await fetch("/antt-core.wasm");
    if (!res.ok) {
      throw new Error(`HTTP ${res.status}`);
    }
    const bytes = await res.arrayBuffer();
    await compileWasmBytes(bytes, "antt-core.wasm");
  } catch (err) {
    setBadge("warn", "No /antt-core.wasm hosted");
    wasmSize.textContent = `Could not fetch /antt-core.wasm (${err.message}). Load a local build below.`;
    fallbackPanel.hidden = false;
    checkBtn.disabled = true;
  }
}

async function runCheck() {
  if (!wasmModule) return;
  checkBtn.disabled = true;
  setResult("idle", "Checking…", `Running antt-core on ${currentFilename}…`, "", "");
  try {
    const { exitCode, stdout, stderr, elapsedMs } = await runAnttCore(wasmModule, {
      filename: currentFilename,
      source: proofSource.value,
    });
    const checkedMatch = stdout.match(/checked:\s*(\d+\s+items?)/);
    const itemsText = checkedMatch ? `${checkedMatch[1]} · ` : "";
    const timing = `${itemsText}exit=${exitCode} · ${elapsedMs.toFixed(1)} ms`;
    if (exitCode === 0) {
      setResult("pass", "Passed", timing, stdout, stderr);
    } else if (exitCode === 3) {
      setResult("limit", "Resource limit", timing, stdout, stderr);
    } else {
      setResult("fail", "Refused", timing, stdout, stderr);
    }
  } catch (err) {
    setResult("fail", "Runtime error", String(err), "", String(err?.stack ?? err));
  } finally {
    checkBtn.disabled = false;
  }
}

exampleSelect.addEventListener("change", () => {
  const ex = EXAMPLES[Number(exampleSelect.value)];
  if (!ex) return;
  currentFilename = ex.filename;
  proofSource.value = ex.source;
});

checkBtn.addEventListener("click", () => {
  void runCheck();
});

proofSource.addEventListener("keydown", (event) => {
  if ((event.ctrlKey || event.metaKey) && event.key === "Enter") {
    event.preventDefault();
    void runCheck();
  }
});

wasmFileInput.addEventListener("change", async () => {
  const file = wasmFileInput.files?.[0];
  if (!file) return;
  setBadge("loading", `Compiling ${file.name}…`);
  try {
    const bytes = await file.arrayBuffer();
    await compileWasmBytes(bytes, file.name);
  } catch (err) {
    setBadge("warn", "Invalid .wasm file");
    setResult("fail", "Compile failed", String(err), "", String(err));
  }
});

populateExamples();
void loadDefaultWasm();
