/-
Copyright (c) 2026 Aviv Bar Natan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aviv Bar Natan
-/

module

public import Cslib.Computability.Machines.Turing.MultiTape.Deterministic

/-!
# Transforming tapes within given cells

`MultiTapeTM.TransformsWithin tm d d' t S` is the run of a whole machine: from its initial state
on the tapes `d` to a halted configuration on the tapes `d'`, with the head of each work tape `i`
within the cells `S i`, where `Tapes` is a configuration without its state. It is reachability in
at most `t` steps (`SetRel.ReachesWithin`) of the step relation restricted to the configurations
with their heads in `S` (`MultiTapeNTM.stepRelIn` of `MultiTapeNTM.inCells S`). The space of a
run is counted once, from `S`. The combinators come with a rule for it, such as
`TransformsWithin.seq` and `TransformsWithin.extendTapes`.

## Main definitions

* `Turing.MultiTapeTM.TransformsWithin`: a run from the initial state to a halted configuration.

## Main results

* `Turing.MultiTapeTM.computesInTimeAndSpace_iff_transformsWithin`: computing in time `t` and space
  `s` is transforming the initial tapes in `t` steps within at most `s` cells.
-/

@[expose] public section

namespace Turing

variable {k : ℕ} {Symbol State : Type*} {input : List Symbol}

namespace MultiTapeTM

variable {tm : MultiTapeTM k Symbol State} {t t' : ℕ} {S : Fin k → Finset ℤ}

/-- `tm` transforms the tapes `d` into the tapes `d'`: it runs from its initial state on `d` to a
halted configuration on `d'` in at most `t` steps, with its heads within `S`. -/
def TransformsWithin (tm : MultiTapeTM k Symbol State) (d d' : Tapes k Symbol input) (t : ℕ)
    (S : Fin k → Finset ℤ) : Prop :=
  (tm.stepRelIn input (MultiTapeNTM.inCells S)).ReachesWithin (d.cfg (some tm.q₀)) (d'.cfg none) t

namespace TransformsWithin

variable {d d' : Tapes k Symbol input}

/-- A transformation takes at least one step, so it starts with its heads within its cells. -/
lemma head_mem (h : tm.TransformsWithin d d' t S) : ∀ i, d.workTapePos i ∈ S i :=
  SetRel.ReachesWithin.head_mem_of_ne h fun e => by simpa using congrArg Cfg.state e

/-- A transformation takes at least one step, so it ends with its heads within its cells. -/
lemma last_mem (h : tm.TransformsWithin d d' t S) : ∀ i, d'.workTapePos i ∈ S i :=
  SetRel.ReachesWithin.last_mem_of_ne h fun e => by simpa using congrArg Cfg.state e

/-- The time bound and the cells of a transformation can be increased. -/
lemma mono {S' : Fin k → Finset ℤ} (h : tm.TransformsWithin d d' t S) (ht : t ≤ t')
    (hS : ∀ i, S i ⊆ S' i) : tm.TransformsWithin d d' t' S' :=
  (SetRel.ReachesWithin.mono_rel (r₁ := tm.stepRelIn input (MultiTapeNTM.inCells S')) h
    fun _ ⟨h, ha, hb⟩ => ⟨h, fun i => hS i (ha i), fun i => hS i (hb i)⟩).mono ht

/-- A machine never reads its output, so a transformation can start with a word already on it. -/
lemma prependOutput (h : tm.TransformsWithin d d' t S) (pre : List Symbol) :
    tm.TransformsWithin ⟨d.inputPos, d.workTapes, d.workTapePos, pre ++ d.output⟩
      ⟨d'.inputPos, d'.workTapes, d'.workTapePos, pre ++ d'.output⟩ t S :=
  SetRel.ReachesWithin.map ((tm.prependOutputHom pre).restrict fun _ hd => hd) h

end TransformsWithin

/-- A machine computes `output` from `input` in time `t` and space `s` exactly when it transforms
its initial tapes into tapes with that output in at most `t` steps, within at most `s` cells. -/
theorem computesInTimeAndSpace_iff_transformsWithin {output : List Symbol} {t s : ℕ} :
    tm.ComputesInTimeAndSpace input output t s ↔
      ∃ d' S, tm.TransformsWithin (.init k input) d' t S ∧ d'.output = output ∧
        ∑ i, (S i).card ≤ s := by
  rw [computesInTimeAndSpace_iff_exists_runPath]
  constructor
  · rintro ⟨p, hh, hl, rfl, ht, hs⟩
    exact ⟨p.last.tapes, p.visitedByTapeHead,
      ⟨p.restrict fun c hc i => p.mem_visitedByTapeHead.mpr ⟨c, hc, rfl⟩, hh,
        Cfg.ext hl rfl rfl rfl rfl, ht⟩, rfl, hs⟩
  · rintro ⟨d', S, ⟨q, hh, hl, ht⟩, rfl, hs⟩
    have hq : q.length ≠ 0 := fun h0 => by
      simpa [hh, hl] using congrArg Cfg.state
        (RelSeries.subsingleton_of_length_eq_zero h0 q.head_mem q.last_mem)
    let p : tm.RunPath input := q.map ⟨id, fun h => h.1⟩
    have hpl : p.last = d'.cfg none := hl
    refine ⟨p, hh, by rw [hpl]; rfl, by rw [hpl]; rfl, ht,
      (p.space_le_sum_card fun c hc => ?_).trans hs⟩
    obtain ⟨c, hc, rfl⟩ := RelSeries.exists_of_mem_map hc
    exact q.mem_of_inter_prod hq hc

end MultiTapeTM

end Turing
