// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! How much address space a heap may take. No yes rests on it.
use std::sync::atomic::{AtomicUsize, Ordering::Relaxed};

static HEAPS: AtomicUsize = AtomicUsize::new(0);

pub struct Share {
    pub bytes: usize,
}

impl Share {
    /// The more heaps the process has, the less the next one gets.
    pub fn take() -> Share {
        Share {
            bytes: (((1u64 << 45) / (8 + 4 * HEAPS.fetch_add(1, Relaxed) as u64))
                .clamp(1 << 20, 1u64 << 37)
                .min(usize::MAX as u64) as usize)
                >> 20
                << 20,
        }
    }
}

impl Drop for Share {
    fn drop(&mut self) {
        HEAPS.fetch_sub(1, Relaxed);
    }
}
