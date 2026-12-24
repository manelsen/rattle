// Copyright 2026 Open Rattle contributors
// SPDX-License-Identifier: Apache-2.0

//! E280's own case: an operator's signs are read another way after the operator has left
//! the table (hidden, covered further down, or refused by a host), or after a refused one
//! lends its level. Each pair below is a BAD text that the written rules refuse and the
//! closest LEGITIMATE text that must stay accepted, above all a new notation defined from
//! the same signs as the hidden one.

use antt_elab::hash::Map;
use antt_elab::session::{CheckOptions, Checked, MemoryModules, check_with};

/// The module tree: `lib.Base` declares the operators, `lib.Ops` the records whose fields
/// re-use their signs, and `lib.App` is the text under test.
const ROOT: &str = "pub mod Base\npub mod Ops\npub mod App\n";

const BASE: &str = "\
pub data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

pub data Bool : Type 0 where
  true : Bool
  false : Bool

infixl 6 ◌+◌
abbrev pub ◌+◌ : ℕ → ℕ → ℕ
a + b = a

infixr 4 ◌⊢◌
abbrev pub ◌⊢◌ : ℕ → ℕ → ℕ
a ⊢ b = b

infixr 4 ◌⊢◌∶◌
abbrev pub ◌⊢◌∶◌ : ℕ → ℕ → ℕ → ℕ
a ⊢ b ∶ c = c
";

const OPS: &str = "\
from lib.Base use ℕ

pub record Plain : Type 0 where
  pub + : ℕ → ℕ → ℕ
  pub ⊢ : ℕ → ℕ → ℕ
  pub ∧ : ℕ → ℕ → ℕ

abbrev pub plain : Plain
plain = record { + = λ a b. b ; ⊢ = λ a b. b ; ∧ = λ a b. a }

pub record Not : Type 0 where
  infixl 6 ◌+◌
  pub ◌+◌ : ℕ → ℕ → ℕ
  infixr 4 ◌⊢◌
  pub ◌⊢◌ : ℕ → ℕ → ℕ
  infixr 6 ◌∧◌
  pub ◌∧◌ : ℕ → ℕ → ℕ

abbrev pub not : Not
not = record { ◌+◌ = λ a b. b ; ◌⊢◌ = λ a b. b ; ◌∧◌ = λ a b. a }
";

const FILES: [(&str, &str); 3] = [("lib", ROOT), ("lib.Base", BASE), ("lib.Ops", OPS)];

fn check_as(module: &str, text: &str) -> Checked {
    let map: Map<String, String> = FILES
        .iter()
        .map(|(k, v)| ((*k).to_string(), (*v).to_string()))
        .collect();
    let mut modules = MemoryModules(map);
    let (module, text) = (module.to_string(), text.to_string());
    antt_terms::with_large_stack(move |stack| {
        check_with(&text, &module, &mut modules, CheckOptions::on(stack))
    })
}

fn check(text: &str) -> Checked {
    check_as("lib.App", text)
}

fn error_texts(c: &Checked) -> Vec<String> {
    let mut out = Vec::new();
    if let Some(e) = &c.stopped {
        out.push(e.message.finding());
    }
    for d in &c.decls {
        for e in &d.errors {
            out.push(e.message.finding());
        }
    }
    out
}

fn assert_refused(c: &Checked, ctx: &str) {
    eprintln!(
        "DUMP refused {ctx}: accepted={} errors={:?} decls={:?}",
        c.accepted(),
        error_texts(c),
        (c.decls.iter())
            .map(|d| (d.name.as_str(), &d.status))
            .collect::<Vec<_>>()
    );
    assert!(
        !c.accepted(),
        "{ctx}: the rules mean to refuse this, but it was accepted; errors={:?} decls={:?}",
        error_texts(c),
        (c.decls.iter())
            .map(|d| (d.name.as_str(), &d.status))
            .collect::<Vec<_>>()
    );
}

fn assert_accepted(c: &Checked, ctx: &str) {
    eprintln!(
        "DUMP accepted {ctx}: accepted={} errors={:?} decls={:?}",
        c.accepted(),
        error_texts(c),
        (c.decls.iter())
            .map(|d| (d.name.as_str(), &d.status))
            .collect::<Vec<_>>()
    );
    assert!(
        c.accepted(),
        "{ctx}: the legitimate text must stay accepted; errors={:?} decls={:?}",
        error_texts(c),
        (c.decls.iter())
            .map(|d| (d.name.as_str(), &d.status))
            .collect::<Vec<_>>()
    );
}

// ---------------------------------------------------------------------------------------------
// HIDDEN: an `open` line binds a name that the imported operator's part is spelled like.
// s2-lexing-layout-mixfix.md:68 ("A name part of an operator in scope cannot be bound (R1)")
// and :238-240 (a part is never tried as an identifier; the two readings are refused).

/// (b) The hidden `◌+◌`'s sign `+` is read as the plain field `+` that the `open` line
///     brought. `f + zero` is the only reading that types: with `◌+◌` live it is ill typed.
#[test]
fn hidden_operator_sign_read_as_a_plain_name_is_refused() {
    let text = "\
from lib.Base use ℕ, zero, ◌+◌
from lib.Ops use Plain, plain

open plain use +

f : (ℕ → ℕ → ℕ) → ℕ → ℕ
f g n = g zero n

bad : ℕ
bad = f + zero
";
    assert_refused(&check(text), "hidden operator read as a plain name");
}

/// The closest legitimate text: a new notation defined from the same signs, `◌+◌` as a
/// record field, opened in place of the imported operator. That must stay accepted.
#[test]
fn a_new_notation_from_the_hidden_operators_signs_is_accepted() {
    let text = "\
from lib.Base use ℕ, zero, ◌+◌
from lib.Ops use Not, not

open not use ◌+◌

good : ℕ
good = zero + zero
";
    assert_accepted(&check(text), "new notation from the same signs");
}

/// (a) The hidden `◌⊢◌`'s sign `⊢` is read by another live operator, `◌⊢◌∶◌`, whose
///     first name part it is. `a ⊢ b ∶ c` types only as the longer, live operator.
///
/// Rule: s2-lexing-layout-mixfix.md:238 refuses only where the text could be read with the
/// word as the name, which it cannot here.
#[test]
fn another_live_operator_that_needs_the_sign_is_accepted() {
    let text = "\
from lib.Base use ℕ, zero, ◌⊢◌, ◌⊢◌∶◌
from lib.Ops use Plain, plain

open plain use ⊢

bad : ℕ
bad = zero ⊢ zero ∶ zero
";
    assert_accepted(
        &check(text),
        "hidden operator read by another live operator",
    );
}

/// The closest legitimate text: the longer operator's own notation, defined locally from
/// the same first sign, is opened and read.
#[test]
fn a_new_notational_use_of_the_same_first_sign_is_accepted() {
    let text = "\
from lib.Base use ℕ, zero, ◌⊢◌, ◌⊢◌∶◌
from lib.Ops use Not, not

open not use ◌⊢◌

good : ℕ
good = zero ⊢ zero
";
    assert_accepted(&check(text), "new notation over the same first sign");
}

/// (d) A plain `∧`, brought by the `open` line, hides the built-in connective; the face is
///     still read by `Prim.Cof.∧` in silence. s2:206-207: the scope checker asks that the
///     name in a face mean one of `Prim.Cof`'s, and a file that hides the sign writes the
///     path.
#[test]
fn hidden_connective_in_a_face_is_refused() {
    let text = "\
from lib.Base use ℕ, zero
from lib.Ops use Plain, plain

open plain use ∧

f : (x y : 𝔽) → ℕ
f x y = hcom 0 1 zero [ x ∧ y ↦ j. zero ]
";
    assert_refused(
        &check(text),
        "hidden connective read by the built-in in a face",
    );
}

/// The legitimate face writes the built-in path, and the new notation is used in a term,
/// away from the face grammar.
#[test]
fn the_built_in_path_in_a_face_and_the_new_notation_in_a_term_are_accepted() {
    let face = "\
from lib.Base use ℕ, zero

f : (x y : 𝔽) → ℕ
f x y = hcom 0 1 zero [ x Prim.Cof.∧ y ↦ j. zero ]
";
    assert_accepted(&check(face), "the built-in connective by its path");
    let term = "\
from lib.Base use ℕ
from lib.Ops use Not, not

open not use ◌∧◌

good : ℕ → ℕ → ℕ
good a b = a ∧ b
";
    assert_accepted(&check(term), "new connective notation in a term");
}

// ---------------------------------------------------------------------------------------------
// COVERED FURTHER DOWN: what the file names itself covers what a glob brings, and a use above
// the declaration is refused. surface-syntax.md:358; s3-scope-and-resolution.md:123-124.

/// The glob's `◌+◌` is covered by the file's own `◌+◌` further down; a use above the
/// declaration must be refused ("the file declares it further down"), not silently read as
/// the glob's operator.
#[test]
fn an_operator_covered_further_down_is_not_read_from_the_glob() {
    let text = "\
pub mod Base
pub mod Ops
from lib.Base use *

bad : ℕ
bad = zero + zero

infixl 6 ◌+◌
abbrev ◌+◌ : ℕ → ℕ → ℕ
◌+◌ a b = b
";
    assert_refused(
        &check_as("lib", text),
        "operator covered by a declaration further down",
    );
}

/// The same declaration is the new notation defined from those signs, and after it the text
/// is read by it and accepted.
#[test]
fn the_declaration_that_covers_the_glob_is_a_new_notation_and_is_accepted() {
    let text = "\
pub mod Base
pub mod Ops
from lib.Base use *

infixl 6 ◌+◌
abbrev ◌+◌ : ℕ → ℕ → ℕ
◌+◌ a b = b

good : ℕ
good = zero + zero
";
    assert_accepted(
        &check_as("lib", text),
        "the covering declaration as a new notation",
    );
}

// ---------------------------------------------------------------------------------------------
// FIXITY LENT: a refused operator stays with its fixity line, which lends its level to the
// longer operator that shares its first name part. s3:42 (a fixity line names a name bound in
// the block) and s3:87-88 (a refused block keeps its names and fixity lines).

/// `◌⊢◌` is refused but its `infixr 4` stays; `◌⊢◌∶◌` has no fixity line of its own and is
/// read at the refused operator's level. The rules mean to refuse the longer use for want of
/// a fixity of its own (s2:229-230), not to lend one.
#[test]
fn a_refused_operators_level_is_not_lent_to_another_operator() {
    let text = "\
from lib.Base use ℕ, zero

infixr 4 ◌⊢◌
◌⊢◌ : ℕ → Missing
◌⊢◌ a = a

◌⊢◌∶◌ : ℕ → ℕ → ℕ → ℕ
◌⊢◌∶◌ a b c = c

bad : ℕ
bad = zero ⊢ zero ∶ zero
";
    assert_refused(&check(text), "fixity lent by a refused operator");
}

/// The legitimate text declares the longer operator's own fixity and is admitted.
#[test]
fn the_longer_operator_with_its_own_fixity_is_accepted() {
    let text = "\
from lib.Base use ℕ, zero, ◌⊢◌∶◌

good : ℕ
good = zero ⊢ zero ∶ zero
";
    assert_accepted(&check(text), "the longer operator with its own fixity");
}

// A host's refusal is covered by `a_host_refuses_names` in src/tests/entry.rs. A refused path does not
// hide the name that a `use` brings; a refused name does (s3-scope-and-resolution.md:223).
