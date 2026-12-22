// Copyright 2026 Open Rattle contributors
// SPDX-License-Identifier: Apache-2.0

use antt_elab::hash::Map;
use antt_elab::session::{CheckOptions, Checked, MemoryModules, check_with};

const BASE: &str = r#"pub data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ
infix 4 ◌≡◌
abbrev pub ◌≡◌ {a} : {A : Type a} → A → A → Type a
◌≡◌ {A = A} x y = Path A x y
abbrev pub refl {a} : {A : Type a} → {x : A} → x ≡ x
refl {x = x} = λ i. x
"#;

fn findings(text: &str, entry: &str, modules: &[(&str, &str)]) -> Vec<String> {
    let map: Map<String, String> = modules
        .iter()
        .map(|(name, src)| ((*name).to_string(), (*src).to_string()))
        .collect();
    let text = text.to_string();
    let entry = entry.to_string();
    antt_terms::with_large_stack(move |stack| {
        let c: Checked = check_with(
            &text,
            &entry,
            &mut MemoryModules(map),
            CheckOptions::on(stack),
        );
        let mut errors = Vec::new();
        if let Some(error) = &c.stopped {
            errors.push(error.message.finding());
        }
        for decl in &c.decls {
            for error in &decl.errors {
                errors.push(error.message.finding());
            }
        }
        for module in &c.modules {
            if let Some(error) = &module.stopped {
                errors.push(error.message.finding());
            }
            for decl in &module.decls {
                for error in &decl.errors {
                    errors.push(error.message.finding());
                }
            }
        }
        errors
    })
}

#[test]
fn record_field_covers_module_operator_in_infix_form() {
    let lib = "pub mod Base\npub mod M\npub mod T\n";
    let m = r#"from lib.Base use ℕ
infixl 6 ◌+◌
abbrev pub ◌+◌ : ℕ → ℕ → ℕ
◌+◌ x y = x
infixl 7 ◌*◌
abbrev pub ◌*◌ : ℕ → ℕ → ℕ
◌*◌ x y = x
"#;
    let t = r#"from lib.Base use ℕ
pub record M : Type 0 where
  pub ◌+◌ : ℕ → ℕ → ℕ
"#;
    let modules = [("lib", lib), ("lib.Base", BASE), ("lib.M", m), ("lib.T", t)];
    let accepted = r#"use lib.M
from lib.T use M
from lib.Base use ℕ, zero

prefix : M → ℕ → ℕ → ℕ
prefix = M.◌+◌

uncovered : ℕ
uncovered = zero M.* zero
"#;
    let errors = findings(accepted, "Test", &modules);
    assert!(errors.is_empty(), "{errors:?}");

    let refused = r#"use lib.M
from lib.T use M
from lib.Base use ℕ, zero

covered : ℕ
covered = zero M.+ zero
"#;
    let errors = findings(refused, "Test", &modules);
    assert!(
        errors.iter().any(|e| e.contains("covers the module's")),
        "{errors:?}"
    );
}

#[test]
fn data_constructor_covers_other_module_operator_in_terms_and_patterns() {
    let lib = "pub mod Base\npub mod M\npub mod T\n";
    let m = r#"from lib.Base use ℕ
pub data Other : Type 0 where
  infixr 5 ◌∷◌
  ◌∷◌ : ℕ → Other → Other
"#;
    let t = r#"from lib.Base use ℕ
pub data M : Type 0 where
  nil : M
  infixr 5 ◌∷◌
  ◌∷◌ : ℕ → M → M
"#;
    let modules = [("lib", lib), ("lib.Base", BASE), ("lib.M", m), ("lib.T", t)];
    let entry = r#"use lib.M
from lib.T use M
from lib.Base use ℕ, zero

term : M → M
term m = zero M.∷ m

pattern : M → M
pattern (x M.∷ xs) = xs
"#;
    let errors = findings(entry, "Test", &modules);
    let covering = errors
        .iter()
        .filter(|e| e.contains("covers the module's"))
        .count();
    assert!(covering >= 2, "{errors:?}");
}

#[test]
fn same_constructor_in_module_and_type_remains_accepted() {
    let lib = "pub mod Base\npub mod L\n";
    let l = r#"from lib.Base use ℕ
pub data L : Type 0 where
  nil : L
  infixr 5 ◌∷◌
  ◌∷◌ : ℕ → L → L
"#;
    let modules = [("lib", lib), ("lib.Base", BASE), ("lib.L", l)];
    let entry = r#"use lib.L
from lib.L use L
from lib.Base use ℕ, zero, ◌≡◌, refl

prefix : ℕ → L → L
prefix = L.◌∷◌

term : L
term = zero L.∷ L.nil

pattern : L → L
pattern L.nil = L.nil
pattern (x L.∷ xs) = x L.∷ xs

proof : (zero L.∷ L.nil) ≡ (L.◌∷◌ zero L.nil)
proof = refl
"#;
    let errors = findings(entry, "Test", &modules);
    assert!(errors.is_empty(), "{errors:?}");
}

#[test]
fn covered_operator_behind_nested_module_row_is_refused() {
    let lib = "pub mod Base\npub mod M\npub mod Q\npub mod T\n";
    let m = r#"from lib.Base use ℕ
infixl 6 ◌+◌
abbrev pub ◌+◌ : ℕ → ℕ → ℕ
◌+◌ x y = x
infixl 7 ◌*◌
abbrev pub ◌*◌ : ℕ → ℕ → ℕ
◌*◌ x y = x
"#;
    let t = r#"from lib.Base use ℕ
pub record M : Type 0 where
  pub ◌+◌ : ℕ → ℕ → ℕ
"#;
    let q = r#"pub use lib.M
pub from lib.T use M
"#;
    let modules = [
        ("lib", lib),
        ("lib.Base", BASE),
        ("lib.M", m),
        ("lib.T", t),
        ("lib.Q", q),
    ];
    let accepted = r#"use lib.Q
from lib.Base use ℕ, zero

uncovered : ℕ
uncovered = zero Q.M.* zero
"#;
    let errors = findings(accepted, "Test", &modules);
    assert!(errors.is_empty(), "{errors:?}");

    let refused = r#"use lib.Q
from lib.Base use ℕ, zero

covered : ℕ
covered = zero Q.M.+ zero
"#;
    let errors = findings(refused, "Test", &modules);
    assert!(
        errors.iter().any(|e| e.contains("covers the module's")),
        "{errors:?}"
    );
}

#[test]
fn covered_operator_with_sibling_postfix_does_not_reparse() {
    let lib = "pub mod Base\npub mod M2\npub mod T\n";
    let m2 = r#"from lib.Base use ℕ
infixl 6 ◌+◌
abbrev pub ◌+◌ : ℕ → ℕ → ℕ
◌+◌ x y = x
infixl 9 ◌+
abbrev pub ◌+ : ℕ → ℕ
◌+ x = x
"#;
    let t = r#"from lib.Base use ℕ
pub record M2 : Type 0 where
  pub ◌+◌ : ℕ → ℕ → ℕ
"#;
    let modules = [
        ("lib", lib),
        ("lib.Base", BASE),
        ("lib.M2", m2),
        ("lib.T", t),
    ];
    let entry = r#"use lib.M2
from lib.T use M2
from lib.Base use ℕ, zero

covered : ℕ
covered = zero M2.+ zero
"#;
    let errors = findings(entry, "Test", &modules);
    assert!(!errors.is_empty(), "expected an error");
    assert!(
        errors.iter().all(|e| e.contains("covers the module's")),
        "{errors:?}"
    );
}
