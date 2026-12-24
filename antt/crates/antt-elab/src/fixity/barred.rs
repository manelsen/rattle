// Copyright 2026 Open Rattle contributors
// SPDX-License-Identifier: Apache-2.0

//! Sequences among which a barred operator stands: one that is in the table, so that its parts are
//! known, and that cannot be used here. A barred operator never decides in silence how a text is read:
//!
//! 1. a section of one is refused;
//! 2. so is a text that can be read whole with one ([`reads`]);
//! 3. else the text is read over the others;
//! 4. and what was used there must not clash with a barred operator that begins alike, unless
//!    it pays for it ([`Operators::pays`]).
//!
//! [`Reader`] tells (2). It follows the resolver's climb step by step, over all operators as candidates, builds no term, and
//! where the candidates of one first part clash it tries each choice instead of refusing. A
//! read gives a set of outcomes, memoized under the resolver's own key, so the cost stays polynomial.

use super::*;

/// Whether a part of a barred operator, or a section of one, is among `items`.
pub(super) fn stand_among<O: Operators>(ops: &O, items: &[SeqItem]) -> bool {
    let saved = depth_now(ops);
    let found = items.iter().any(|item| match item {
        SeqItem::Part { text, .. } => ops.with_part(text).into_iter().any(|op| ops.barred(op)),
        SeqItem::Section { op, .. } => ops.barred(*op),
        SeqItem::SigmaBinder(_, beneath, _, _) => {
            ops.answer_beneath(*beneath);
            false
        }
        _ => false,
    });
    ops.answer_beneath(saved);
    found
}

/// [`super::resolve`] where barred operators [`stand_among`] `items`.
pub(super) fn resolve<O: Operators>(
    ast: &mut Ast,
    ops: &O,
    items: Vec<SeqItem>,
    seq_span: Span,
    stack: StackBudget,
) -> Result<Resolved, FixityError> {
    let saved = depth_now(ops);
    let depths = depths(&items, saved);
    let read = checked(ast, ops, items, &depths, seq_span, stack);
    ops.answer_beneath(saved);
    read
}

/// [`resolve`], which puts back the depth that this leaves in force.
fn checked<O: Operators>(
    ast: &mut Ast,
    ops: &O,
    items: Vec<SeqItem>,
    depths: &[u32],
    seq_span: Span,
    stack: StackBudget,
) -> Result<Resolved, FixityError> {
    for (item, &depth) in items.iter().zip(depths) {
        ops.answer_beneath(depth);
        if let SeqItem::Section { op, span, .. } = item
            && ops.barred(*op)
        {
            let part = first_part(ops.pattern(*op)).map_or("", |(_, part)| part);
            return Err(FixityError::part_cannot_stand(ops, part, *span, *op));
        }
    }
    ops.answer_beneath(depths[0]);
    if let Some(Some(op)) = reads(ast, ops, &items, seq_span, stack)? {
        let (part, span) = where_it_stands(ops, &items, depths, op).unwrap_or(("", seq_span));
        return Err(FixityError::part_cannot_stand(ops, part, span, op));
    }
    // (where each part stands, the depth there, and the operator that it belongs to, if that and each other that has it are barred; a section is not written in its parts)
    let parts = Vec::from_iter(items.iter().zip(depths).filter_map(|(item, &depth)| {
        let SeqItem::Part { text, span } = item else {
            return None;
        };
        ops.answer_beneath(depth);
        let its = ops.with_part(text);
        let all_barred = its.iter().all(|&op| ops.barred(op));
        Some((*span, depth, its.first().copied().filter(|_| all_barred)))
    }));
    ops.answer_beneath(depths[0]);
    let read = resolve_over_all(ast, &WithoutBarred(ops), items, seq_span, stack);
    let read = read.map_err(|mut e| {
        // (a text that ends in an error at a part which no other operator has is refused for that operator)
        let at = (parts.iter()).find(|(span, ..)| span.start == e.span.start);
        if let Some(&(span, _, Some(op))) = at
            && e.kind == ScopeErrorKind::Scope
        {
            (e.span, e.barred) = (span, Some(op));
        }
        e
    })?;
    for (used, written) in &read.uses {
        let at = |first: &Span| parts.iter().find(|(span, ..)| span == first);
        if let Some(&(span, depth, _)) = written.first().and_then(at) {
            ops.answer_beneath(depth);
            owes_nothing(ops, *used, span)?;
        }
    }
    Ok(read)
}

/// The depth in force at each item: that of the last Σ binder before it, and else `outside`.
fn depths(items: &[SeqItem], outside: u32) -> Vec<u32> {
    let mut depth = outside;
    let at = |item: &SeqItem| match item {
        SeqItem::SigmaBinder(_, beneath, _, _) => std::mem::replace(&mut depth, *beneath),
        _ => depth,
    };
    items.iter().map(at).collect()
}

/// The depth beneath which `ops` answers.
fn depth_now<O: Operators>(ops: &O) -> u32 {
    let now = ops.answer_beneath(0);
    ops.answer_beneath(now);
    now
}

/// The first name part of a pattern, and whether an operand stands before it.
fn first_part(pattern: &[PatElem]) -> Option<(bool, &str)> {
    match pattern {
        [PatElem::Hole, PatElem::Part(first), ..] => Some((true, first)),
        [PatElem::Part(first), ..] => Some((false, first)),
        _ => None,
    }
}

/// The part of `op` to name where it is refused: its first one, if that stands among `items` where `op` is barred, and else any. The depth there is left in force.
fn where_it_stands<'a, O: Operators>(
    ops: &O,
    items: &'a [SeqItem],
    depths: &[u32],
    op: OpId,
) -> Option<(&'a str, Span)> {
    let pattern = ops.pattern(op);
    let first = first_part(pattern).map(|(_, part)| part);
    let its = |&(item, &depth): &(&'a SeqItem, &u32)| {
        ops.answer_beneath(depth);
        let its =
            |text: &str| (pattern.iter()).any(|it| matches!(it, PatElem::Part(p) if p == text));
        matches!(item, SeqItem::Part { text, .. } if its(text)) && ops.barred(op)
    };
    let all = Vec::from_iter(items.iter().zip(depths).filter(its));
    let is_first =
        |item: &SeqItem| matches!(item, SeqItem::Part { text, .. } if Some(&**text) == first);
    let (item, depth) = *(all.iter().find(|it| is_first(it.0))).or(all.first())?;
    ops.answer_beneath(*depth);
    match item {
        SeqItem::Part { text, span } => Some((text, *span)),
        _ => None,
    }
}

/// That no barred operator which begins as `used` does, at `span`, clashes with it unpaid. After an operand, another fixity is a clash; between two prefix operators, another level.
/// A closed operator has no fixity to clash by.
fn owes_nothing<O: Operators>(ops: &O, used: OpId, span: Span) -> Result<(), FixityError> {
    let ends_open = |op| ops.pattern(op).last() == Some(&PatElem::Hole);
    let Some((led, first)) = first_part(ops.pattern(used)) else {
        return Ok(());
    };
    let its_own = ops.fixity(used);
    for barred in ops.starting_with(led, first) {
        if !ops.barred(barred) {
            continue;
        }
        let its = ops.fixity(barred);
        if led {
            if its != its_own && !ops.pays(used, barred) {
                return Err(FixityError::share_no_fixity_between(
                    ops, used, barred, span,
                ));
            }
        } else if ends_open(used)
            && ends_open(barred)
            && let (Some(own), Some(other)) = (its_own, its)
            && own.level != other.level
            && !ops.pays(used, barred)
        {
            let levels = (own.level, other.level);
            return Err(FixityError::share_no_level_between(
                ops, span, used, barred, levels.0, levels.1,
            ));
        }
    }
    Ok(())
}

/// The table without the operators that are barred where they would begin. A refusal still names them (`with_part`).
struct WithoutBarred<'a, O: Operators>(&'a O);

impl<O: Operators> Operators for WithoutBarred<'_, O> {
    fn name(&self, op: OpId) -> &str {
        self.0.name(op)
    }

    fn pattern(&self, op: OpId) -> &[PatElem] {
        self.0.pattern(op)
    }

    fn info(&self, op: OpId) -> OpInfo {
        self.0.info(op)
    }

    fn fixity(&self, op: OpId) -> Option<Fixity> {
        self.0.fixity(op)
    }

    fn starting_with(&self, led: bool, part: &str) -> impl Iterator<Item = OpId> + '_ {
        let all = self.0.starting_with(led, part);
        all.filter(|&op| !self.0.barred(op))
    }

    fn with_part(&self, part: &str) -> Vec<OpId> {
        self.0.with_part(part)
    }

    fn answer_beneath(&self, depth: u32) -> u32 {
        self.0.answer_beneath(depth)
    }

    fn barred(&self, op: OpId) -> bool {
        self.0.barred(op)
    }
}

/// Whether `items` can be read to the end (`None`: no), and the first barred operator of a reading that does so, if one has any. A budget that gives out
/// refuses as the resolver's `too_deep` does. (`ast` and `seq_span` are for its place.)
pub(crate) fn reads<O: Operators>(
    ast: &Ast,
    ops: &O,
    items: &[SeqItem],
    seq_span: Span,
    stack: StackBudget,
) -> Result<Option<Option<OpId>>, FixityError> {
    let saved = depth_now(ops);
    let mut reader = Reader {
        ops,
        items,
        stack,
        ast,
        seq_span,
        depths: depths(items, saved),
        memo: Map::new(),
    };
    let outcomes = reader.expr(0, MIN, None, &[]);
    ops.answer_beneath(saved);
    let whole = outcomes?
        .into_iter()
        .filter(|(end, ..)| *end == items.len());
    let barred = Vec::from_iter(whole.map(|(_, _, barred)| barred));
    Ok((!barred.is_empty()).then(|| barred.into_iter().flatten().next()))
}

/// (end position, level of the loosest operator at the top, first barred operator used)
type Outcome = (usize, Option<u32>, Option<OpId>);

struct Reader<'a, O: Operators> {
    ops: &'a O,
    items: &'a [SeqItem],
    stack: StackBudget,
    ast: &'a Ast,
    seq_span: Span,
    /// the depth in force at each item: of the last Σ binder before it, or the sequence's own
    depths: Vec<u32>,
    memo: Map<MemoKey, Vec<Outcome>>,
}

fn push(out: &mut Vec<Outcome>, outcome: Outcome) {
    if !out.contains(&outcome) {
        out.push(outcome);
    }
}

/// Whether two matches are the same outcome: same end, winner and barred holes.
fn same_match(a: &(usize, Cand, Option<OpId>), b: &(usize, Cand, Option<OpId>)) -> bool {
    a.0 == b.0 && a.1.op == b.1.op && a.2 == b.2
}

impl<O: Operators> Reader<'_, O> {
    fn at_depth(&self, pos: usize) {
        self.ops.answer_beneath(self.depths[pos]);
    }

    fn fixity_at(&self, pos: usize, op: OpId) -> Option<Fixity> {
        self.at_depth(pos);
        self.ops.fixity(op)
    }

    fn barred_at(&self, pos: usize, op: OpId) -> Option<OpId> {
        self.at_depth(pos);
        self.ops.barred(op).then_some(op)
    }

    fn peek(&self, pos: usize) -> Option<&SeqItem> {
        self.items.get(pos)
    }

    fn peek_part(&self, pos: usize) -> Option<&str> {
        match self.peek(pos) {
            Some(SeqItem::Part { text, .. }) => Some(text.as_str()),
            _ => None,
        }
    }

    fn at_stop(&self, pos: usize, stops: &[Vec<String>]) -> bool {
        matches!((self.peek_part(pos), stops.last()), (Some(p), Some(top)) if top.iter().any(|s| s == p))
    }

    fn item_span(&self, pos: usize) -> Span {
        (self.peek(pos)).map_or(self.seq_span, |item| item.span(self.ast))
    }

    fn too_deep(&self, pos: usize) -> FixityError {
        FixityError::too_deep_at(self.item_span(pos), self.stack)
    }

    /// Operators (and sections) whose pattern in force starts at `pos` in role `led`.
    fn candidates(&self, pos: usize, led: bool) -> Vec<Cand> {
        self.at_depth(pos);
        match &self.items[pos] {
            SeqItem::Part { text, .. } => self
                .ops
                .starting_with(led, text)
                .map(|id| {
                    let pat = self.ops.pattern(id).to_vec();
                    let holes = pat.iter().filter(|e| **e == PatElem::Hole).count();
                    Cand {
                        op: id,
                        pat,
                        at: 0,
                        open: vec![false; holes],
                    }
                })
                .collect(),
            SeqItem::Section { op, kept, .. } => {
                let full = self.ops.pattern(*op);
                let mut pat = Vec::new();
                let mut h = 0;
                for e in full {
                    match e {
                        PatElem::Hole => {
                            if !kept[h] {
                                pat.push(PatElem::Hole);
                            }
                            h += 1;
                        }
                        PatElem::Part(s) => pat.push(PatElem::Part(s.clone())),
                    }
                }
                let starts_hole = matches!(pat.first(), Some(PatElem::Hole));
                if starts_hole == led {
                    vec![Cand {
                        op: *op,
                        pat,
                        at: 0,
                        open: kept.clone(),
                    }]
                } else {
                    Vec::new()
                }
            }
            _ => Vec::new(),
        }
    }

    /// Whether `pos` is a stop, in the innermost stop parts, for the part there.
    fn next_starts_operand(&self, pos: usize, min: i64, stops: &[Vec<String>]) -> bool {
        match self.peek(pos) {
            None => false,
            _ if self.at_stop(pos, stops) => false,
            Some(SeqItem::Operand(_)) => true,
            Some(SeqItem::SigmaBinder(..)) => (TIMES_LEVEL as i64) >= min,
            Some(SeqItem::Part { .. } | SeqItem::Section { .. }) => {
                let nud = self.candidates(pos, false);
                !nud.is_empty()
                    && nud.iter().any(|c| {
                        let prefix = matches!(c.pat.last(), Some(PatElem::Hole));
                        !prefix
                            || self
                                .fixity_at(pos, c.op)
                                .is_none_or(|f| (f.level as i64) >= min)
                    })
            }
            Some(_) => false,
        }
    }

    fn still_to_come(&self, pos: usize, parts: &[String]) -> bool {
        self.items[pos.min(self.items.len())..].iter().any(
            |item| matches!(item, SeqItem::Part { text, .. } if parts.iter().any(|p| p == text)),
        )
    }

    /// Refuses, as [`super::Resolver::may_follow`] does, whether `fx` cannot follow here.
    fn may_follow_fails(fx: Fixity, top: Option<u32>, before: [Option<Fixity>; 2]) -> bool {
        let left_min = match fx.assoc {
            Assoc::Left => fx.level as i64,
            _ => fx.level as i64 + 1,
        };
        if let Some(t) = top
            && (t as i64) < left_min
            && !(t == fx.level && before[0].is_some())
        {
            return true;
        }
        for prev in before.into_iter().flatten() {
            if prev.level == fx.level && (prev.assoc != fx.assoc || fx.assoc == Assoc::Non) {
                return true;
            }
        }
        false
    }

    fn expr(
        &mut self,
        pos: usize,
        min: i64,
        opener: Option<Fixity>,
        stops: &[Vec<String>],
    ) -> Result<Vec<Outcome>, FixityError> {
        if self.stack.exhausted() {
            return Err(self.too_deep(pos));
        }
        let assoc = |a: Assoc| match a {
            Assoc::Left => 0u8,
            Assoc::Right => 1,
            Assoc::Non => 2,
        };
        let key: MemoKey = (
            pos,
            min,
            opener.map(|f| (f.level, assoc(f.assoc))),
            stops.last().cloned(),
        );
        if let Some(hit) = self.memo.get(&key) {
            return Ok(hit.clone());
        }
        let result = self.expr_uncached(pos, min, opener, stops)?;
        self.memo.insert(key, result.clone());
        Ok(result)
    }

    fn expr_uncached(
        &mut self,
        pos: usize,
        min: i64,
        opener: Option<Fixity>,
        stops: &[Vec<String>],
    ) -> Result<Vec<Outcome>, FixityError> {
        // (work: position, top level, last fixity of this chain, first barred used)
        type Work = (usize, Option<u32>, Option<Fixity>, Option<OpId>);
        let mut results: Vec<Outcome> = Vec::new();
        let mut work: Vec<Work> = Vec::new();
        let mut seen: Vec<Work> = Vec::new();
        for (mid, level, barred) in self.operand(pos, min, stops)? {
            work.push((mid, level, None, barred));
        }
        while let Some((at, top, last, barred)) = work.pop() {
            let state = (at, top, last, barred);
            if seen.contains(&state) {
                continue;
            }
            seen.push(state);
            if self.at_stop(at, stops) || self.peek(at).is_none() {
                push(&mut results, (at, top, barred));
                continue;
            }
            match self.peek(at).expect("peeked above").clone() {
                SeqItem::Times(_) => {
                    let fx = Fixity {
                        assoc: Assoc::Right,
                        level: TIMES_LEVEL,
                    };
                    if (fx.level as i64) < min {
                        push(&mut results, (at, top, barred));
                        continue;
                    }
                    if Self::may_follow_fails(fx, top, [last, opener]) {
                        continue;
                    }
                    for (end, _, rhs_barred) in
                        self.expr(at + 1, fx.level as i64, Some(fx), stops)?
                    {
                        work.push((
                            end,
                            Some(top.map_or(fx.level, |t| t.min(fx.level))),
                            Some(fx),
                            barred.or(rhs_barred),
                        ));
                    }
                }
                SeqItem::Part { .. } | SeqItem::Section { .. } => {
                    let cands = self.candidates(at, true);
                    if cands.is_empty() {
                        push(&mut results, (at, top, barred));
                        continue;
                    }
                    let is_section = matches!(self.peek(at), Some(SeqItem::Section { .. }));
                    // (each distinct fixity is a choice; a candidate with none has, for this
                    // reading, the current minimum as its level, and stands beside anything)
                    let mut choices: Vec<Option<Fixity>> = Vec::new();
                    for c in &cands {
                        let f = self.fixity_at(at, c.op);
                        if !choices.contains(&f) {
                            choices.push(f);
                        }
                    }
                    for choice in choices {
                        if let Some(f) = choice
                            && (f.level as i64) < min
                        {
                            push(&mut results, (at, top, barred));
                            continue;
                        }
                        let pool: Vec<Cand> = cands
                            .iter()
                            .filter(|c| self.fixity_at(at, c.op) == choice)
                            .cloned()
                            .collect();
                        let all_postfix = !pool.is_empty() && pool.iter().all(Cand::ends_in_a_part);
                        let untold = choice.is_some()
                            && !all_postfix
                            && pool.iter().any(Cand::ends_in_a_part);
                        let (right_min, opener_match) = match choice {
                            Some(f) => {
                                let fx = if all_postfix {
                                    Fixity {
                                        assoc: Assoc::Left,
                                        level: f.level,
                                    }
                                } else {
                                    f
                                };
                                let right_min = match fx.assoc {
                                    Assoc::Right => fx.level as i64,
                                    _ => fx.level as i64 + 1,
                                };
                                (right_min, Some(fx))
                            }
                            None => (min, None),
                        };
                        if let Some(f) = choice
                            && !untold
                        {
                            let fx = if all_postfix {
                                Fixity {
                                    assoc: Assoc::Left,
                                    level: f.level,
                                }
                            } else {
                                f
                            };
                            if Self::may_follow_fails(fx, top, [last, opener]) {
                                continue;
                            }
                        }
                        let matched = if is_section {
                            self.match_section(pool[0].clone(), at, stops, right_min, opener_match)?
                        } else {
                            let allowed: Vec<OpId> = pool.iter().map(|c| c.op).collect();
                            self.match_pattern(
                                cands.clone(),
                                2,
                                at + 1,
                                stops,
                                right_min,
                                opener_match,
                                &allowed,
                            )?
                        };
                        for (end, winner, holes_barred) in matched {
                            let (new_top, new_last) = match choice {
                                Some(f) => {
                                    let fx = if all_postfix || (untold && winner.ends_in_a_part()) {
                                        Fixity {
                                            assoc: Assoc::Left,
                                            level: f.level,
                                        }
                                    } else {
                                        f
                                    };
                                    if untold && Self::may_follow_fails(fx, top, [last, opener]) {
                                        continue;
                                    }
                                    (Some(top.map_or(fx.level, |t| t.min(fx.level))), Some(fx))
                                }
                                None => (top, None),
                            };
                            let used = barred
                                .or_else(|| self.barred_at(at, winner.op))
                                .or(holes_barred);
                            work.push((end, new_top, new_last, used));
                        }
                    }
                }
                _ => push(&mut results, (at, top, barred)),
            }
        }
        Ok(results)
    }

    fn operand(
        &mut self,
        pos: usize,
        min: i64,
        stops: &[Vec<String>],
    ) -> Result<Vec<Outcome>, FixityError> {
        let mut results: Vec<Outcome> = Vec::new();
        // (the spine: position, first barred used — level is none here)
        let mut states: Vec<(usize, Option<OpId>)> = Vec::new();
        let mut seen: Vec<(usize, Option<OpId>)> = Vec::new();
        for (mid, level, barred) in self.nud(pos, min, stops)? {
            if level.is_some() {
                push(&mut results, (mid, level, barred));
            } else {
                states.push((mid, barred));
            }
        }
        while let Some((at, barred)) = states.pop() {
            if seen.contains(&(at, barred)) {
                continue;
            }
            seen.push((at, barred));
            let finish =
                |results: &mut Vec<Outcome>, at: usize, barred: Option<OpId>, items: &[SeqItem]| {
                    let mut end = at;
                    while matches!(items.get(end), Some(SeqItem::Restrict(..))) {
                        end += 1;
                    }
                    push(results, (end, None, barred));
                };
            if self.at_stop(at, stops) || self.peek(at).is_none() {
                finish(&mut results, at, barred, self.items);
                continue;
            }
            match self.peek(at).expect("peeked above").clone() {
                SeqItem::Operand(_) | SeqItem::Named(..) | SeqItem::Levels(..) => {
                    states.push((at + 1, barred));
                }
                SeqItem::Part { .. } => {
                    let nud = self.candidates(at, false);
                    let closed_only = !nud.is_empty()
                        && nud
                            .iter()
                            .all(|c| !matches!(c.pat.last(), Some(PatElem::Hole)));
                    if closed_only && self.candidates(at, true).is_empty() {
                        for (end, _, arg_barred) in self.nud(at, MIN, stops)? {
                            states.push((end, barred.or(arg_barred)));
                        }
                    } else {
                        finish(&mut results, at, barred, self.items);
                    }
                }
                _ => finish(&mut results, at, barred, self.items),
            }
        }
        Ok(results)
    }

    fn nud(
        &mut self,
        pos: usize,
        min: i64,
        stops: &[Vec<String>],
    ) -> Result<Vec<Outcome>, FixityError> {
        let mut results: Vec<Outcome> = Vec::new();
        let Some(first) = self.peek(pos).cloned() else {
            return Ok(results);
        };
        if self.at_stop(pos, stops) {
            return Ok(results);
        }
        match first {
            SeqItem::Operand(_) => push(&mut results, (pos + 1, None, None)),
            SeqItem::SigmaBinder(..) => {
                if (TIMES_LEVEL as i64) >= min {
                    let fx = Fixity {
                        assoc: Assoc::Right,
                        level: TIMES_LEVEL,
                    };
                    for (end, _, barred) in
                        self.expr(pos + 1, TIMES_LEVEL as i64, Some(fx), stops)?
                    {
                        if end == self.items.len() {
                            push(&mut results, (end, Some(TIMES_LEVEL), barred));
                        }
                    }
                }
            }
            SeqItem::Part { .. } => {
                let cands = self.candidates(pos, false);
                if cands.is_empty() {
                    return Ok(results);
                }
                let is_prefix = |c: &Cand| matches!(c.pat.last(), Some(PatElem::Hole));
                let prefix: Vec<Cand> = cands.iter().filter(|c| is_prefix(c)).cloned().collect();
                if prefix.is_empty() {
                    let allowed: Vec<OpId> = cands.iter().map(|c| c.op).collect();
                    for (end, winner, holes_barred) in
                        self.match_pattern(cands.clone(), 1, pos + 1, stops, MIN, None, &allowed)?
                    {
                        let used = self.barred_at(pos, winner.op).or(holes_barred);
                        push(&mut results, (end, None, used));
                    }
                } else {
                    // (each distinct level of the prefix candidates is a choice; closed ones
                    // go with every choice, and one with no fixity has the current minimum)
                    let effective = |this: &Self, c: &Cand| {
                        this.fixity_at(pos, c.op).map_or(min, |f| f.level as i64)
                    };
                    let mut levels: Vec<i64> = Vec::new();
                    for c in &prefix {
                        let level = effective(self, c);
                        if !levels.contains(&level) {
                            levels.push(level);
                        }
                    }
                    for level in levels {
                        if level < min {
                            continue;
                        }
                        let opener = (level >= 0).then_some(Fixity {
                            assoc: Assoc::Right,
                            level: level as u32,
                        });
                        let allowed: Vec<OpId> = cands
                            .iter()
                            .filter(|c| !is_prefix(c) || effective(self, c) == level)
                            .map(|c| c.op)
                            .collect();
                        for (end, winner, holes_barred) in self.match_pattern(
                            cands.clone(),
                            1,
                            pos + 1,
                            stops,
                            level,
                            opener,
                            &allowed,
                        )? {
                            let used = self.barred_at(pos, winner.op).or(holes_barred);
                            let out_level = is_prefix(&winner).then_some(level.max(0) as u32);
                            push(&mut results, (end, out_level, used));
                        }
                    }
                }
            }
            SeqItem::Section { op, .. } => {
                let cands = self.candidates(pos, false);
                if cands.is_empty() {
                    return Ok(results);
                }
                let cand = cands[0].clone();
                let is_prefix = matches!(cand.pat.last(), Some(PatElem::Hole));
                let fx = self.fixity_at(pos, op);
                if is_prefix {
                    let level = fx.map_or(min, |f| f.level as i64);
                    if level < min {
                        return Ok(results);
                    }
                }
                let trailing_min = fx.map_or(MIN, |f| f.level as i64);
                let opener = fx.map(|f| Fixity {
                    assoc: Assoc::Right,
                    level: f.level,
                });
                for (end, _, trailing_barred) in
                    self.match_section(cand.clone(), pos, stops, trailing_min, opener)?
                {
                    let used = self.barred_at(pos, op).or(trailing_barred);
                    let out_level = if is_prefix {
                        Some(fx.map_or(min.max(0) as u32, |f| f.level))
                    } else {
                        None
                    };
                    push(&mut results, (end, out_level, used));
                }
            }
            _ => {}
        }
        Ok(results)
    }

    /// Matching `cands`, of which the part at pattern index `start - 1` has been consumed, reading from `pos`. Only a candidate in
    /// `allowed` may complete. Returns (end, winner, barred used in its holes).
    #[allow(clippy::too_many_arguments)]
    fn match_pattern(
        &mut self,
        cands: Vec<Cand>,
        start: usize,
        pos: usize,
        stops: &[Vec<String>],
        trailing_min: i64,
        opener: Option<Fixity>,
        allowed: &[OpId],
    ) -> Result<Vec<(usize, Cand, Option<OpId>)>, FixityError> {
        let mut cands = cands;
        for c in &mut cands {
            c.at = start;
        }
        self.match_from(cands, pos, None, stops, trailing_min, opener, allowed)
    }

    #[allow(clippy::too_many_arguments)]
    fn match_from(
        &mut self,
        cands: Vec<Cand>,
        pos: usize,
        acc_barred: Option<OpId>,
        stops: &[Vec<String>],
        trailing_min: i64,
        opener: Option<Fixity>,
        allowed: &[OpId],
    ) -> Result<Vec<(usize, Cand, Option<OpId>)>, FixityError> {
        if self.stack.exhausted() {
            return Err(self.too_deep(pos));
        }
        let longer: Vec<Cand> = cands
            .iter()
            .filter(|c| c.wants_internal_hole())
            .cloned()
            .collect();
        let complete: Vec<Cand> = cands
            .iter()
            .filter(|c| c.complete() && allowed.contains(&c.op))
            .cloned()
            .collect();
        if longer.is_empty() {
            return self.finish(complete, pos, acc_barred, stops, trailing_min, opener);
        }
        let stop_parts: Vec<String> = longer
            .iter()
            .map(|c| match &c.pat[c.at + 1] {
                PatElem::Part(s) => s.clone(),
                PatElem::Hole => String::new(),
            })
            .collect();
        if !complete.is_empty()
            && !(self.next_starts_operand(pos, MIN, stops) && self.still_to_come(pos, &stop_parts))
        {
            return self.finish(complete, pos, acc_barred, stops, trailing_min, opener);
        }
        let mut hole_stops: Vec<Vec<String>> = stops.to_vec();
        hole_stops.push(stop_parts);
        let hole_outcomes = self.hole(&longer, pos, &hole_stops, stops)?;
        if hole_outcomes.is_empty() {
            if complete.is_empty() {
                return Ok(Vec::new());
            }
            return self.finish(complete, pos, acc_barred, stops, trailing_min, opener);
        }
        let mut out: Vec<(usize, Cand, Option<OpId>)> = Vec::new();
        let add = |out: &mut Vec<(usize, Cand, Option<OpId>)>,
                   found: Vec<(usize, Cand, Option<OpId>)>| {
            for one in found {
                if !out.iter().any(|held| same_match(held, &one)) {
                    out.push(one);
                }
            }
        };
        for (end, _, hole_barred) in hole_outcomes {
            let next = self.peek_part(end).map(str::to_string);
            let continuing: Vec<Cand> = longer
                .iter()
                .filter(
                    |c| matches!((&c.pat[c.at + 1], &next), (PatElem::Part(s), Some(n)) if s == n),
                )
                .cloned()
                .collect();
            if continuing.is_empty() {
                if !complete.is_empty() {
                    let found = self.finish(
                        complete.clone(),
                        pos,
                        acc_barred,
                        stops,
                        trailing_min,
                        opener,
                    )?;
                    add(&mut out, found);
                }
                continue;
            }
            let next_cands: Vec<Cand> = continuing
                .into_iter()
                .map(|mut c| {
                    c.at += 2;
                    c
                })
                .collect();
            let found = self.match_from(
                next_cands,
                end + 1,
                acc_barred.or(hole_barred),
                stops,
                trailing_min,
                opener,
                allowed,
            )?;
            add(&mut out, found);
        }
        Ok(out)
    }

    /// Among candidates complete here, each that fits what follows finishes (a trailing hole
    /// reads its operand here); if none fits, the first complete one is tried, as the resolver
    /// tries the only one it picks there.
    fn finish(
        &mut self,
        complete: Vec<Cand>,
        pos: usize,
        acc_barred: Option<OpId>,
        stops: &[Vec<String>],
        trailing_min: i64,
        opener: Option<Fixity>,
    ) -> Result<Vec<(usize, Cand, Option<OpId>)>, FixityError> {
        let operand_follows = self.next_starts_operand(pos, trailing_min, stops);
        let fitting: Vec<Cand> = complete
            .iter()
            .filter(|c| c.trailing_hole_only() == operand_follows)
            .cloned()
            .collect();
        let picks: Vec<Cand> = if fitting.is_empty() {
            complete.into_iter().take(1).collect()
        } else {
            fitting
        };
        let mut out: Vec<(usize, Cand, Option<OpId>)> = Vec::new();
        for pick in picks {
            if pick.trailing_hole_only() {
                for (end, _, trailing_barred) in self.expr(pos, trailing_min, opener, stops)? {
                    let one = (end, pick.clone(), acc_barred.or(trailing_barred));
                    if !out.iter().any(|held| same_match(held, &one)) {
                        out.push(one);
                    }
                }
            } else {
                let one = (pos, pick, acc_barred);
                if !out.iter().any(|held| same_match(held, &one)) {
                    out.push(one);
                }
            }
        }
        Ok(out)
    }

    fn match_section(
        &mut self,
        cand: Cand,
        pos: usize,
        stops: &[Vec<String>],
        trailing_min: i64,
        opener: Option<Fixity>,
    ) -> Result<Vec<(usize, Cand, Option<OpId>)>, FixityError> {
        let internal_deleted = cand
            .pat
            .windows(3)
            .any(|w| matches!(w, [PatElem::Part(_), PatElem::Hole, PatElem::Part(_)]));
        if internal_deleted {
            return Ok(Vec::new());
        }
        let mut done = cand;
        if matches!(done.pat.first(), Some(PatElem::Hole)) {
            done.at = 1;
        }
        while matches!(done.pat.get(done.at), Some(PatElem::Part(_))) {
            done.at += 1;
        }
        if done.trailing_hole_only() {
            let mut out = Vec::new();
            for (end, _, trailing_barred) in self.expr(pos + 1, trailing_min, opener, stops)? {
                done.at = done.pat.len();
                out.push((end, done.clone(), trailing_barred));
            }
            Ok(out)
        } else {
            Ok(vec![(pos + 1, done, None)])
        }
    }

    /// An internal hole of `wanting`: a full expression, ended by the innermost stop parts.
    /// `stops_with_new` ends with the wanting operators' next parts; `enclosing` is the rest.
    fn hole(
        &mut self,
        wanting: &[Cand],
        pos: usize,
        stops_with_new: &[Vec<String>],
        enclosing: &[Vec<String>],
    ) -> Result<Vec<Outcome>, FixityError> {
        let stray = match self.peek(pos) {
            Some(SeqItem::Part { text, .. })
                if Self::first_part_only(wanting) && !self.at_stop(pos, stops_with_new) =>
            {
                self.at_depth(pos);
                self.ops.starting_with(false, text).next().is_none()
                    && (self.ops.starting_with(true, text).next().is_some()
                        || enclosing.iter().flatten().any(|p| p == text))
            }
            _ => false,
        };
        if self.at_stop(pos, stops_with_new) || self.peek(pos).is_none() || stray {
            return Ok(Vec::new());
        }
        self.expr(pos, MIN, None, stops_with_new)
    }

    fn first_part_only(wanting: &[Cand]) -> bool {
        wanting
            .first()
            .is_some_and(|c| c.at == 1 && matches!(c.pat.first(), Some(PatElem::Part(_))))
    }
}
