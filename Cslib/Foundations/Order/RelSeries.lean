/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Aviv Bar Natan
-/

module

public import Cslib.Init
public import Mathlib.Order.RelSeries

/-!
# Members of relation series

The members of mapped and joined relation series.

## Main results

* `RelSeries.mem_map`: the members of a mapped series are the images of the members.
* `RelSeries.mem_smash`: the members of two joined series are the members of either.
-/

@[expose] public section

variable {α β : Type*} {r : SetRel α α} {r' : SetRel β β}

namespace RelSeries

/-- The members of a mapped series are the images of the members. -/
@[simp]
lemma mem_map {p : RelSeries r} {f : r.Hom r'} {b : β} : b ∈ p.map f ↔ ∃ a ∈ p, f a = b :=
  ⟨fun ⟨i, hi⟩ => ⟨p i, ⟨i, rfl⟩, hi⟩, fun ⟨_, ⟨i, hi⟩, h⟩ => ⟨i, by simp [← h, ← hi]⟩⟩

/-- The members of two joined series are the members of either. -/
@[simp]
lemma mem_smash {p q : RelSeries r} {h : p.last = q.head} {a : α} :
    a ∈ p.smash q h ↔ a ∈ p ∨ a ∈ q := by
  refine ⟨fun ⟨j, hj⟩ => ?_, ?_⟩
  · subst hj
    refine Fin.addCases (m := p.length) (n := q.length + 1) (fun j => .inl ⟨j.castSucc, ?_⟩)
      (fun j => .inr ⟨j, ?_⟩) j <;> simp [smash]
  rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
  · exact ⟨Fin.castLE (by simp) i, smash_castLE h i⟩
  · induction i using Fin.cases with
    | zero => exact ⟨Fin.castLE (by simp) (Fin.last p.length), (smash_castLE h _).trans h⟩
    | succ i => exact ⟨(Fin.natAdd p.length i).succ, smash_succ_natAdd h i⟩

end RelSeries
