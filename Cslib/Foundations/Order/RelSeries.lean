/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Aviv Bar Natan
-/

module

public import Cslib.Foundations.Relation.RelatesInSteps
public import Mathlib.Order.RelSeries

/-!
# Relation series and bounded reachability

Lemmas on the members of relation series, and the translation between relation series and
`Relation.RelatesWithinStepsOn`.

## Main results

* `Relation.relatesWithinStepsOn_iff_exists_relSeries`: `b` is reachable from `a` in at most `n`
  steps within `P` exactly when there is a relation series from `a` to `b` of length at most `n`
  whose members all satisfy `P`.
-/

@[expose] public section

open scoped SetRel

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

/-- A series whose members satisfy `P` relates its ends within `P`, in its length. -/
lemma relatesWithinStepsOn {P : α → Prop} (p : RelSeries r) (hp : ∀ x ∈ p, P x) :
    Relation.RelatesWithinStepsOn (· ~[r] ·) P p.head p.last p.length := by
  induction p using RelSeries.inductionOn' with
  | singleton x => exact .refl (hp x ⟨0, rfl⟩)
  | snoc p x hx ih =>
    simpa using (ih fun y hy => hp y (RelSeries.mem_snoc.mpr (.inl hy))).tail hx
      (hp x (RelSeries.mem_snoc.mpr (.inr rfl)))

end RelSeries

namespace Relation

/-- `b` is reachable from `a` in at most `n` steps of `r` within `P` exactly when there is a
relation series of `r` from `a` to `b` of length at most `n` whose members all satisfy `P`. -/
theorem relatesWithinStepsOn_iff_exists_relSeries {P : α → Prop} {a b : α} {n : ℕ} :
    RelatesWithinStepsOn (· ~[r] ·) P a b n ↔
      ∃ p : RelSeries r, p.head = a ∧ p.last = b ∧ p.length ≤ n ∧ ∀ x ∈ p, P x := by
  constructor
  · rintro ⟨ha, m, hm, h⟩
    suffices ∃ p : RelSeries r, p.head = a ∧ p.last = b ∧ p.length ≤ m ∧ ∀ x ∈ p, P x from
      let ⟨p, hh, hl, hlen, hp⟩ := this
      ⟨p, hh, hl, hlen.trans hm, hp⟩
    clear hm
    induction h with
    | refl => exact ⟨.singleton r a, rfl, rfl, le_rfl, fun _ ⟨_, hx⟩ => hx ▸ ha⟩
    | tail _ y _ _ hxy ih =>
      obtain ⟨p, hh, hl, hlen, hp⟩ := ih
      refine ⟨p.snoc y (hl ▸ hxy.1), by simp [hh], by simp, by simpa using hlen, fun x hx => ?_⟩
      rcases RelSeries.mem_snoc.mp hx with hx | rfl
      exacts [hp x hx, hxy.2]
  · rintro ⟨p, rfl, rfl, hn, hp⟩
    exact (p.relatesWithinStepsOn hp).mono hn fun _ h => h

end Relation
