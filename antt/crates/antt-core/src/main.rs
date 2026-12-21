// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![forbid(unsafe_code)]

#[cfg(not(target_arch = "wasm32"))]
#[global_allocator]
static GLOBAL: mimalloc::MiMalloc = mimalloc::MiMalloc;

fn main() {
    antt_core::run(&[])
}
