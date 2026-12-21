#!/usr/bin/env node
// End-to-end test harness for the browser WASI Preview 1 embedder (site/wasi-mem.js)
// against a built antt-core.wasm binary. Uses zero Node WASI APIs so it exercises
// the exact same pure-JS WASI shim that runs in browsers.
//
// Usage: node docs/wasm-checker-test.mjs [path/to/antt-core.wasm]

import assert from "node:assert/strict";
import { readFile } from "node:fs/promises";
import path from "node:path";
import { fileURLToPath } from "node:url";
import { gzipSync } from "node:zlib";
import { EXAMPLES } from "../site/checker-examples.js";
import { runAnttCore } from "../site/wasi-mem.js";

const ROOT = path.resolve(path.dirname(fileURLToPath(import.meta.url)), "..");
const wasmPath = path.resolve(
  process.argv[2] ?? path.join(ROOT, "antt/target/wasm32-wasip1/release/antt-core.wasm"),
);

const RAW_BUDGET_BYTES = Math.round(6.5 * 1024 * 1024);
const GZIP_BUDGET_BYTES = Math.round(2.5 * 1024 * 1024);

const wasmBytes = await readFile(wasmPath);
const gzipBytes = gzipSync(wasmBytes, { level: 9 });

const rawMiB = (wasmBytes.byteLength / (1024 * 1024)).toFixed(2);
const gzipMiB = (gzipBytes.byteLength / (1024 * 1024)).toFixed(2);
console.log(`wasm: ${wasmPath}`);
console.log(
  `size: ${rawMiB} MiB raw (budget <= 6.50 MiB), ${gzipMiB} MiB gzipped (budget <= 2.50 MiB)`,
);

assert.ok(
  wasmBytes.byteLength <= RAW_BUDGET_BYTES,
  `raw .wasm size ${wasmBytes.byteLength} exceeds budget ${RAW_BUDGET_BYTES}`,
);
assert.ok(
  gzipBytes.byteLength <= GZIP_BUDGET_BYTES,
  `gzipped .wasm size ${gzipBytes.byteLength} exceeds budget ${GZIP_BUDGET_BYTES}`,
);

const wasmModule = await WebAssembly.compile(wasmBytes);

for (const ex of EXAMPLES) {
  const res = await runAnttCore(wasmModule, {
    filename: ex.filename,
    source: ex.source,
  });
  console.log(
    `  ${ex.filename.padEnd(22)} exit=${res.exitCode} expected=${ex.expectedExitCode} elapsed=${res.elapsedMs.toFixed(1)}ms`,
  );
  assert.equal(
    res.exitCode,
    ex.expectedExitCode,
    `${ex.filename}: expected exit ${ex.expectedExitCode}, got ${res.exitCode}\nstdout:\n${res.stdout}\nstderr:\n${res.stderr}`,
  );
  if (ex.expectedExitCode === 0) {
    assert.match(res.stdout, /\bpassed\b/, `${ex.filename}: stdout missing 'passed'`);
    if (ex.expectedItems) {
      assert.match(
        res.stdout,
        new RegExp(`checked:\\s*${ex.expectedItems}\\s+items?`),
        `${ex.filename}: expected ${ex.expectedItems} items in stdout:\n${res.stdout}`,
      );
    }
  } else {
    assert.ok(res.stderr.trim().length > 0, `${ex.filename}: expected diagnostic on stderr`);
  }
}

console.log(`OK: ${EXAMPLES.length}/${EXAMPLES.length} browser WASI checks passed within budget.`);
