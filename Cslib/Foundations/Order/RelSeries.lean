/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Aviv Bar Natan
-/

module

public import Cslib.Init
public import Cslib.Foundations.Relation.RelatesInSteps
public import Mathlib.Order.RelSeries

/-!
# Relation series

Membership lemmas for `RelSeries.map` and `RelSeries.smash`, and reachability within a subset.

`SetRel.RelatesWithinStepsOn r s a b n` says that `b` is reachable from `a` in at most `n` steps of
`r` within the subgraph induced by `s`: there is a relation series of `r` from `a` to `b` of length
at most `n` all of whose members lie in `s`. In particular `a` and `b` lie in `s`. Forgetting `s`,
this is `Relation.RelatesWithinSteps`.

## Main definitions

* `SetRel.RelatesWithinStepsOn`: reachability in at most `n` steps within a subset.

## Main results

* `RelSeries.exists_of_mem_map`, `RelSeries.mem_or_mem_of_mem_smash`: the members of mapped and
  joined series.
* `SetRel.RelatesWithinStepsOn.trans`: reachability within `s` is transitive, the step bounds
  adding.
* `SetRel.RelatesWithinStepsOn.map`: a homomorphism of relations that maps `s` to `t` preserves
  reachability within them.
* `SetRel.relatesWithinStepsOn_univ`: within the whole type, this is
  `Relation.RelatesWithinSteps`.
-/

@[expose] public section

variable {α β : Type*} {r : SetRel α α} {r' : SetRel β β}

namespace RelSeries

/-- A member of a mapped series is the image of a member. -/
lemma exists_of_mem_map {p : RelSeries r} {f : r.Hom r'} {b : β} (hb : b ∈ p.map f) :
    ∃ a ∈ p, f a = b :=
  let ⟨i, hi⟩ := hb
  ⟨p i, ⟨i, rfl⟩, hi⟩

/-- A member of two joined series lies on one of them. -/
lemma mem_or_mem_of_mem_smash {p q : RelSeries r} {h : p.last = q.head} {a : α}
    (ha : a ∈ p.smash q h) : a ∈ p ∨ a ∈ q := by
  obtain ⟨j, rfl⟩ := ha
  refine Fin.addCases (m := p.length) (n := q.length + 1) (fun j => .inl ⟨j.castSucc, ?_⟩)
    (fun j => .inr ⟨j, ?_⟩) j <;> simp [smash]

end RelSeries

namespace SetRel

/-- `b` is reachable from `a` in at most `n` steps of `r` within the subgraph induced by `s`: there
is a relation series of `r` from `a` to `b` of length at most `n` whose members all lie in `s`. -/
def RelatesWithinStepsOn (r : SetRel α α) (s : Set α) (a b : α) (n : ℕ) : Prop :=
  ∃ p : RelSeries r, p.head = a ∧ p.last = b ∧ p.length ≤ n ∧ ∀ x ∈ p, x ∈ s

namespace RelatesWithinStepsOn

variable {s t : Set α} {u : Set β} {a b c : α} {m n : ℕ}

/-- The start lies in the subset. -/
lemma left_mem (h : r.RelatesWithinStepsOn s a b n) : a ∈ s :=
  let ⟨p, hh, _, _, hp⟩ := h
  hh ▸ hp _ p.head_mem

/-- The end lies in the subset. -/
lemma right_mem (h : r.RelatesWithinStepsOn s a b n) : b ∈ s :=
  let ⟨p, _, hl, _, hp⟩ := h
  hl ▸ hp _ p.last_mem

/-- An element of `s` reaches itself in no steps. -/
lemma refl (ha : a ∈ s) : r.RelatesWithinStepsOn s a a 0 :=
  ⟨.singleton r a, rfl, rfl, le_rfl, fun _ ⟨_, hx⟩ => hx ▸ ha⟩

/-- A step between elements of `s` reaches within `s` in one step. -/
lemma single (h : a ~[r] b) (ha : a ∈ s) (hb : b ∈ s) : r.RelatesWithinStepsOn s a b 1 :=
  ⟨(RelSeries.singleton r a).snoc b (show ((RelSeries.singleton r a).last, b) ∈ r from h),
    by simp, by simp, by simp, fun _ hx => by
    rcases RelSeries.mem_snoc.mp hx with ⟨_, rfl⟩ | rfl <;> assumption⟩

/-- Reachability within `s` is transitive, the step bounds adding. -/
@[trans]
lemma trans (h : r.RelatesWithinStepsOn s a b m) (h' : r.RelatesWithinStepsOn s b c n) :
    r.RelatesWithinStepsOn s a c (m + n) :=
  let ⟨p, hh, hl, hm, hp⟩ := h
  let ⟨q, hh', hl', hn, hq⟩ := h'
  ⟨p.smash q (hl.trans hh'.symm), by simp [hh], by simp [hl'], by simp; lia,
    fun _ hx => (RelSeries.mem_or_mem_of_mem_smash hx).elim (hp _) (hq _)⟩

/-- A step from an element of `s`, followed by reachability within `s`. -/
lemma head (h : a ~[r] b) (ha : a ∈ s) (h' : r.RelatesWithinStepsOn s b c n) :
    r.RelatesWithinStepsOn s a c (n + 1) := by
  rw [Nat.add_comm]
  exact (single h ha h'.left_mem).trans h'

/-- Reachability within `s`, followed by a step to an element of `s`. -/
lemma tail (h : r.RelatesWithinStepsOn s a b n) (h' : b ~[r] c) (hc : c ∈ s) :
    r.RelatesWithinStepsOn s a c (n + 1) :=
  h.trans (single h' h.right_mem hc)

/-- The step bound and the subset can be enlarged. -/
lemma mono (h : r.RelatesWithinStepsOn s a b m) (hn : m ≤ n) (hst : s ⊆ t) :
    r.RelatesWithinStepsOn t a b n :=
  let ⟨p, hh, hl, hm, hp⟩ := h
  ⟨p, hh, hl, hm.trans hn, fun x hx => hst (hp x hx)⟩

/-- A homomorphism of relations that maps `s` to `u` preserves reachability within them. -/
lemma map (f : r.Hom r') (h : r.RelatesWithinStepsOn s a b n) (hf : Set.MapsTo f s u) :
    r'.RelatesWithinStepsOn u (f a) (f b) n :=
  let ⟨p, hh, hl, hn, hp⟩ := h
  ⟨p.map f, by simp [hh], by simp [hl], hn, fun _ hy =>
    let ⟨x, hx, e⟩ := RelSeries.exists_of_mem_map hy
    e ▸ hf (hp x hx)⟩

/-- In no steps, an element of `s` reaches only itself. -/
@[simp]
lemma zero_iff : r.RelatesWithinStepsOn s a b 0 ↔ a = b ∧ a ∈ s := by
  refine ⟨fun h => ?_, fun ⟨hab, ha⟩ => hab ▸ refl ha⟩
  obtain ⟨p, rfl, rfl, hp, hs⟩ := h
  exact ⟨RelSeries.subsingleton_of_length_eq_zero (by lia) p.head_mem p.last_mem,
    hs _ p.head_mem⟩

/-- Forgetting the subset, `b` is reachable from `a` in at most `n` steps. -/
lemma relatesWithinSteps (h : r.RelatesWithinStepsOn s a b n) :
    Relation.RelatesWithinSteps (· ~[r] ·) a b n := by
  obtain ⟨p, rfl, rfl, hn, -⟩ := h
  refine ⟨p.length, hn, ?_⟩
  clear hn
  induction p using RelSeries.inductionOn' with
  | singleton x => exact .refl x
  | snoc p x hx ih => simpa using Relation.RelatesInSteps.tail _ _ _ _ ih hx

/-- Forgetting the subset and the bound, `b` is reachable from `a`. -/
lemma reflTransGen (h : r.RelatesWithinStepsOn s a b n) : Relation.ReflTransGen (· ~[r] ·) a b :=
  let ⟨_, _, h⟩ := h.relatesWithinSteps
  h.reflTransGen

end RelatesWithinStepsOn

/-- Within the whole type, reachability within a subset is `Relation.RelatesWithinSteps`. -/
@[simp]
theorem relatesWithinStepsOn_univ {a b : α} {n : ℕ} :
    r.RelatesWithinStepsOn Set.univ a b n ↔ Relation.RelatesWithinSteps (· ~[r] ·) a b n := by
  refine ⟨RelatesWithinStepsOn.relatesWithinSteps, ?_⟩
  rintro ⟨m, hm, h⟩
  refine RelatesWithinStepsOn.mono ?_ hm subset_rfl
  clear hm
  induction h with
  | refl => exact .refl trivial
  | tail _ _ _ _ hxy ih => exact ih.tail hxy trivial

end SetRel
