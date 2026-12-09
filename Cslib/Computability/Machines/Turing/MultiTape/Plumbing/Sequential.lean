/-
Copyright (c) 2026 Christian Reitwiessner and Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger, Aviv Bar Natan
-/

module

public import Cslib.Computability.Machines.Turing.MultiTape.Plumbing.TransformsTapes
public import Cslib.Computability.Machines.Turing.MultiTape.Space.TransformsWithin

/-!
# Sequential composition of machines on shared tapes

`seq tm₀ tm₁` behaves like `tm₀` until `tm₀` would halt, at which point it continues as `tm₁`,
started in its initial state on the tapes as `tm₀` left them. The state space is
`State₀ ⊕ State₁`, and the *halting transition* of the first phase is mapped to the initial state
of the second, so the handoff costs no extra step.

At the specification level this is `transformsTapes_seq`: transformations compose, with the time
and space bounds adding. The postcondition of `TransformsTapes` is what makes the proof direct:
the first machine halts in a full `wordsCfg`, which is exactly a starting configuration for the
second.

## Main results

* `Turing.MultiTapeTM.seq`: the composed machine.
* `Turing.MultiTapeTM.TransformsWithin.seq`: transformations of tapes compose, the times adding.
* `Turing.MultiTapeTM.transformsTapes_seq`: transformations compose, bounds adding.
-/

@[expose] public section

namespace Turing

variable {k : ℕ} {Symbol State₀ State₁ : Type*} {input : List Symbol}

namespace MultiTapeTM

/-- The sequential composition of `tm₀` and `tm₁`: it behaves like `tm₀` until `tm₀` would halt,
at which point it switches to the initial state of `tm₁` and behaves like `tm₁`. The switch is
folded into the halting transition of `tm₀`, so it costs no step. -/
noncomputable abbrev seq (tm₀ : MultiTapeTM k Symbol State₀) (tm₁ : MultiTapeTM k Symbol State₁) :
    MultiTapeTM k Symbol (State₀ ⊕ State₁) :=
  combine tm₀ tm₁ (handOver tm₁.q₀) (Option.map .inr) (.inl tm₀.q₀)

variable {tm₀ : MultiTapeTM k Symbol State₀} {tm₁ : MultiTapeTM k Symbol State₁}

/-- **Sequential composition of transformations.** If `tm₀` transforms `d` into `d'` and `tm₁`
transforms `d'` into `d''`, then `seq` transforms `d` into `d''`: it takes the running steps of
`tm₀`, whose halted configuration becomes the start of `tm₁`, then the steps of `tm₁`. The times
add. -/
theorem TransformsWithin.seq {d d' d'' : Tapes k Symbol input} {t₀ t₁ : ℕ}
    {S : Fin k → Finset ℤ} (h₀ : tm₀.TransformsWithin d d' t₀ S)
    (h₁ : tm₁.TransformsWithin d' d'' t₁ S) : (tm₀.seq tm₁).TransformsWithin d d'' (t₀ + t₁) S :=
  (SetRel.ReachesWithin.mapRefl
    ((combineLeftHom (handOver_some _)).restrictRefl fun _ h => h) h₀).trans
    (SetRel.ReachesWithin.map (combineRightHom.restrict fun _ h => h) h₁)

/-- **Sequential composition of transformations.** If the postcondition of the first
transformation implies the precondition of the second, the composed machine performs the two
transformations one after the other, with the time and space bounds adding and the emitted words
concatenating. -/
theorem transformsTapes_seq
    {P₀ P₁ : (input : List Symbol) → (Fin k → List Symbol) → Prop}
    {Q₀ Q₁ : (input : List Symbol) → (Fin k → List Symbol) → (Fin k → List Symbol) →
      List Symbol → Prop}
    {t₀ s₀ t₁ s₁ : ℕ}
    (h₀ : TransformsTapes tm₀ P₀ Q₀ t₀ s₀) (h₁ : TransformsTapes tm₁ P₁ Q₁ t₁ s₁)
    (hmid : ∀ input ws ws' e, P₀ input ws → Q₀ input ws ws' e → P₁ input ws') :
    TransformsTapes (tm₀.seq tm₁) P₀
      (fun input ws ws'' e => ∃ ws' e₀ e₁, Q₀ input ws ws' e₀ ∧ Q₁ input ws' ws'' e₁ ∧
        e = e₀ ++ e₁)
      (t₀ + t₁) (s₀ + s₁) := by
  rw [transformsTapes_iff_transformsWithin] at h₀ h₁ ⊢
  intro input ws out hP₀
  obtain ⟨ws', e₀, hQ₀, S₀, r₀, hs₀⟩ := h₀ input ws out hP₀
  obtain ⟨ws'', e₁, hQ₁, S₁, r₁, hs₁⟩ := h₁ input ws' (out ++ e₀) (hmid input ws ws' e₀ hP₀ hQ₀)
  refine ⟨ws'', e₀ ++ e₁, ⟨ws', e₀, e₁, hQ₀, hQ₁, rfl⟩, fun i => S₀ i ∪ S₁ i, ?_, ?_⟩
  · rw [← List.append_assoc]
    exact (r₀.mono le_rfl fun _ => Finset.subset_union_left).seq
      (r₁.mono le_rfl fun _ => Finset.subset_union_right)
  · exact (Finset.sum_le_sum fun i _ => Finset.card_union_le _ _).trans
      (Finset.sum_add_distrib.trans_le (Nat.add_le_add hs₀ hs₁))

end MultiTapeTM

end Turing
