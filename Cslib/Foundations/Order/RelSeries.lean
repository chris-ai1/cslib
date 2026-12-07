/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Aviv Bar Natan
-/

module

public import Cslib.Init
public import Mathlib.Order.RelSeries

/-!
# Reachability within a subset, via relation series

`SetRel.RelatesWithinStepsOn r P a b n` says that `b` is reachable from `a` in at most `n` steps of
`r` within the subgraph induced by `P`: there is a relation series of `r` from `a` to `b` of length
at most `n` all of whose members satisfy `P`. In particular `a` and `b` satisfy `P`.

## Main definitions

* `SetRel.RelatesWithinStepsOn`: reachability in at most `n` steps within `P`.

## Main results

* `SetRel.RelatesWithinStepsOn.trans`: runs compose, the step bounds adding.
* `SetRel.RelatesWithinStepsOn.map`: a homomorphism of relations that maps `P` into `Q` maps runs
  within `P` to runs within `Q`.
-/

@[expose] public section

variable {α β : Type*} {r : SetRel α α} {s : SetRel β β}

namespace RelSeries

/-- A member of a mapped series is the image of a member. -/
lemma exists_of_mem_map {p : RelSeries r} {f : r.Hom s} {b : β} (hb : b ∈ p.map f) :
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

/-- `b` is reachable from `a` in at most `n` steps of `r` within the subgraph induced by `P`: there
is a relation series of `r` from `a` to `b` of length at most `n` whose members all satisfy `P`. -/
def RelatesWithinStepsOn (r : SetRel α α) (P : α → Prop) (a b : α) (n : ℕ) : Prop :=
  ∃ p : RelSeries r, p.head = a ∧ p.last = b ∧ p.length ≤ n ∧ ∀ x ∈ p, P x

namespace RelatesWithinStepsOn

variable {P P' : α → Prop} {Q : β → Prop} {a b c : α} {m n : ℕ}

/-- A run starts within `P`. -/
lemma head_mem (h : r.RelatesWithinStepsOn P a b n) : P a :=
  let ⟨p, hh, _, _, hp⟩ := h
  hh ▸ hp _ p.head_mem

/-- A run ends within `P`. -/
lemma last_mem (h : r.RelatesWithinStepsOn P a b n) : P b :=
  let ⟨p, _, hl, _, hp⟩ := h
  hl ▸ hp _ p.last_mem

/-- An element within `P` reaches itself in no steps. -/
lemma refl (ha : P a) : r.RelatesWithinStepsOn P a a 0 :=
  ⟨.singleton r a, rfl, rfl, le_rfl, fun _ ⟨_, hx⟩ => hx ▸ ha⟩

/-- A step between elements within `P` is a run of one step. -/
lemma single (h : a ~[r] b) (ha : P a) (hb : P b) : r.RelatesWithinStepsOn P a b 1 :=
  ⟨(RelSeries.singleton r a).snoc b (show ((RelSeries.singleton r a).last, b) ∈ r from h),
    by simp, by simp, by simp, fun _ hx => by
    rcases RelSeries.mem_snoc.mp hx with ⟨_, rfl⟩ | rfl <;> assumption⟩

/-- Runs compose, the step bounds adding. -/
lemma trans (h : r.RelatesWithinStepsOn P a b m) (h' : r.RelatesWithinStepsOn P b c n) :
    r.RelatesWithinStepsOn P a c (m + n) :=
  let ⟨p, hh, hl, hm, hp⟩ := h
  let ⟨q, hh', hl', hn, hq⟩ := h'
  ⟨p.smash q (hl.trans hh'.symm), by simp [hh], by simp [hl'], by simp; lia,
    fun _ hx => (RelSeries.mem_or_mem_of_mem_smash hx).elim (hp _) (hq _)⟩

/-- A step from an element within `P`, followed by a run, is a run. -/
lemma head (h : a ~[r] b) (ha : P a) (h' : r.RelatesWithinStepsOn P b c n) :
    r.RelatesWithinStepsOn P a c (n + 1) :=
  Nat.add_comm 1 n ▸ (single h ha h'.head_mem).trans h'

/-- A run followed by a step to an element within `P` is a run. -/
lemma tail (h : r.RelatesWithinStepsOn P a b n) (h' : b ~[r] c) (hc : P c) :
    r.RelatesWithinStepsOn P a c (n + 1) :=
  h.trans (single h' h.last_mem hc)

/-- The step bound and the subset can be enlarged. -/
lemma mono (h : r.RelatesWithinStepsOn P a b m) (hn : m ≤ n) (hP : ∀ x, P x → P' x) :
    r.RelatesWithinStepsOn P' a b n :=
  let ⟨p, hh, hl, hm, hp⟩ := h
  ⟨p, hh, hl, hm.trans hn, fun x hx => hP x (hp x hx)⟩

/-- A homomorphism of relations that maps `P` into `Q` maps runs within `P` to runs within `Q`. -/
lemma map (f : r.Hom s) (h : r.RelatesWithinStepsOn P a b n) (hP : ∀ x, P x → Q (f x)) :
    s.RelatesWithinStepsOn Q (f a) (f b) n :=
  let ⟨p, hh, hl, hn, hp⟩ := h
  ⟨p.map f, by simp [hh], by simp [hl], hn, fun _ hy =>
    let ⟨x, hx, e⟩ := RelSeries.exists_of_mem_map hy
    e ▸ hP x (hp x hx)⟩

end RelatesWithinStepsOn

end SetRel
