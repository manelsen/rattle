# Running the AnTT Proof Checker in the Browser (WebAssembly)

`antt-core` compiles to `wasm32-wasip1` and runs inside modern browsers through the
zero-dependency in-memory WASI Preview 1 embedder in `site/wasi-mem.js` and the static
page `site/check.html`.

## Prerequisites

- Rust nightly pinned in `antt/rust-toolchain.toml` (`nightly-2026-08-15`)
- The `wasm32-wasip1` target and `rust-src` component (needed for `-Z build-std=std,panic_unwind`):

```sh
cd antt
rustup target add wasm32-wasip1
rustup component add rust-src
```

## Building `antt-core.wasm`

`antt-judge` and `antt-proved` require `panic = "unwind"` so resource limits unwind cleanly
to the kernel door. On `wasm32-wasip1`, this uses WebAssembly exception handling (supported
in current Chrome, Firefox, Safari, and Node.js) and a 4 MiB shadow stack matching
`antt-core`'s default `wasm32` `StackBudget`:

```sh
cd antt
RUSTFLAGS="-C panic=unwind -C target-feature=+exception-handling -C link-arg=-zstack-size=4194304" \
  cargo build --release -Z build-std=std,panic_unwind --target wasm32-wasip1 -p antt-core
```

The output binary is `antt/target/wasm32-wasip1/release/antt-core.wasm`.

> **Stack size note:** On `wasm32`, `antt-core`'s `StackBudget` trusts `--stack` (default
> 4 MiB), while the actual linear shadow stack is fixed at link time by `-zstack-size`.
> Always link with `-C link-arg=-zstack-size=4194304` (or at least the `--stack` value you
> intend to pass); building without `-zstack-size`, or passing a `--stack` larger than the
> linked stack size, will trap on deep terms instead of stopping cleanly with exit code 3.

## Size budget

| Metric | Measured (`release`) | Budget |
|---|---:|---:|
| Uncompressed `.wasm` | 5.61 MiB | &le; 6.50 MiB |
| Gzipped (`.wasm.gz`, level 9) | 1.67 MiB | &le; 2.50 MiB |

No `.wasm` binary is committed to Git; `docs/wasm-checker-test.mjs` enforces both budgets
against a locally built artifact.

## End-to-end verification

Run the Node.js test harness (it imports `site/wasi-mem.js` directly without `node:wasi`,
exercising the exact browser WASI shim and bundled examples):

```sh
node docs/wasm-checker-test.mjs antt/target/wasm32-wasip1/release/antt-core.wasm
```

## Previewing `site/check.html` locally

Copy `antt-core.wasm` into `site/` (do not commit it) or load it through the page's file
picker:

```sh
cp antt/target/wasm32-wasip1/release/antt-core.wasm site/antt-core.wasm
python3 -m http.server -d site 8080
```

Then open `http://localhost:8080/check.html`.
