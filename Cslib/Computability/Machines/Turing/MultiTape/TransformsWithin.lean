/-
Copyright (c) 2026 Aviv Bar Natan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aviv Bar Natan
-/

module

public import Cslib.Computability.Machines.Turing.MultiTape.Deterministic

/-!
# Transformations of tapes within given cells

`MultiTapeNTM.TransformsWithin ntm d d' t S` says that `ntm` runs from its initial state on the
tapes `d` to a halted configuration on the tapes `d'` in at most `t` steps, with the head of each
work tape `i` within the cells `S i`. Here `Tapes` is a configuration without its state. It is
`SetRel.ReachesWithin` for the steps of `ntm` and the configurations satisfying
`Cfg.HeadsWithin S`, so its lemmas such as `mono` and `map` apply directly. Transformations
compose through the rules of the combinators, such as `TransformsWithin.seq` and
`TransformsWithin.extendTapes`, and the space of a transformation is counted once, from `S`.

`MultiTapeTM.TransformsTapes` is the older specification of a machine, by pre- and postconditions
on the words on its tapes and bounds on its run paths.

## Main definitions

* `Turing.Tapes`: a configuration without its state.
* `Turing.MultiTapeNTM.TransformsWithin`: a run from the initial state to a halted configuration.

## Main results

* `Turing.MultiTapeTM.computesInTimeAndSpace_iff_transformsWithin`: computing in time `t` and space
  `s` is transforming the initial tapes in `t` steps within at most `s` cells.
-/

@[expose] public section

namespace Turing

variable {k : ℕ} {Symbol State : Type*} {input : List Symbol}

/-- The tapes of a configuration: everything but the state. -/
@[ext]
structure Tapes (k : ℕ) (Symbol : Type*) (input : List Symbol) where
  /-- the position of the input head, shifted by one -/
  inputPos : Fin (input.length + 2)
  /-- the work tapes -/
  workTapes : Fin k → ℤ → Option Symbol
  /-- the positions of the heads on the work tapes -/
  workTapePos : Fin k → ℤ
  /-- the contents of the write-only output tape -/
  output : List Symbol

/-- The configuration with the tapes `d` and the state `q`. -/
@[simps -fullyApplied]
def Tapes.cfg (d : Tapes k Symbol input) (q : Option State) : Cfg k Symbol State input :=
  ⟨q, d.inputPos, d.workTapes, d.workTapePos, d.output⟩

/-- The tapes of a configuration. -/
@[simps -fullyApplied]
def Cfg.tapes (c : Cfg k Symbol State input) : Tapes k Symbol input :=
  ⟨c.inputPos, c.workTapes, c.workTapePos, c.output⟩

@[simp]
lemma Tapes.tapes_cfg (d : Tapes k Symbol input) (q : Option State) : (d.cfg q).tapes = d :=
  rfl

@[simp]
lemma Cfg.tapes_cfg_state (c : Cfg k Symbol State input) : c.tapes.cfg c.state = c :=
  rfl

/-- The tapes a machine starts on. -/
@[simps -fullyApplied]
def Tapes.init (k : ℕ) (input : List Symbol) : Tapes k Symbol input :=
  ⟨1, fun _ _ => none, fun _ => 0, []⟩

namespace MultiTapeNTM

variable {ntm : MultiTapeNTM k Symbol State} {t : ℕ} {S : Fin k → Finset ℤ}

/-- `ntm` transforms the tapes `d` into the tapes `d'`: it runs from its initial state on `d` to a
halted configuration on `d'` in at most `t` steps, with its heads within `S`. -/
def TransformsWithin (ntm : MultiTapeNTM k Symbol State) (d d' : Tapes k Symbol input) (t : ℕ)
    (S : Fin k → Finset ℤ) : Prop :=
  (ntm.stepRel input).ReachesWithin {c | c.HeadsWithin S} (d.cfg (some ntm.q₀))
    (d'.cfg none) t

/-- A machine never reads its output, so a transformation can start with a word already on it. -/
lemma TransformsWithin.prependOutput {d d' : Tapes k Symbol input}
    (h : ntm.TransformsWithin d d' t S) (pre : List Symbol) :
    ntm.TransformsWithin { d with output := pre ++ d.output }
      { d' with output := pre ++ d'.output } t S :=
  h.map (ntm.prependOutputHom pre) fun _ hd => hd

end MultiTapeNTM

/-- A machine computes `output` from `input` in time `t` and space `s` exactly when it transforms
its initial tapes into tapes with that output in at most `t` steps, within at most `s` cells. -/
theorem MultiTapeTM.computesInTimeAndSpace_iff_transformsWithin {tm : MultiTapeTM k Symbol State}
    {output : List Symbol} {t s : ℕ} :
    tm.ComputesInTimeAndSpace input output t s ↔
      ∃ d' S, tm.TransformsWithin (.init k input) d' t S ∧ d'.output = output ∧
        ∑ i, (S i).card ≤ s := by
  rw [computesInTimeAndSpace_iff_exists_runPath]
  constructor
  · rintro ⟨p, hh, hl, rfl, ht, hs⟩
    obtain ⟨S, h, hS⟩ :=
      MultiTapeNTM.exists_runPath_iff_reachesWithin.mp ⟨p, hh, rfl, ht, hs⟩
    exact ⟨p.last.tapes, S,
      (show p.last.tapes.cfg none = p.last from Cfg.ext hl.symm rfl rfl rfl rfl) ▸ h, rfl, hS⟩
  · rintro ⟨d', S, h, rfl, hs⟩
    obtain ⟨p, hh, hl, ht, hs⟩ :=
      MultiTapeNTM.exists_runPath_iff_reachesWithin.mpr ⟨S, h, hs⟩
    exact ⟨p, hh, by rw [hl]; rfl, by rw [hl]; rfl, ht, hs⟩

end Turing
