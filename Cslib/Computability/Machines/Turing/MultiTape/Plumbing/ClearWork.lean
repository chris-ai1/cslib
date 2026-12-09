/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module

public import Mathlib.Algebra.BigOperators.Fin
public import Cslib.Computability.Machines.Turing.MultiTape.Plumbing.ExtendTapes
public import Cslib.Computability.Machines.Turing.MultiTape.Plumbing.ForwardWork
public import Cslib.Computability.Machines.Turing.MultiTape.Plumbing.RewindWork
public import Cslib.Computability.Machines.Turing.MultiTape.Plumbing.Sequential

/-!
# A machine that clears a work tape

`clearWork Symbol` erases the word on its work tape and returns the head to the start. It never
moves the input head and never outputs. It is the sequential composition of two one-tape machines:

* `forwardWork Symbol` moves the head right over the word until it reads the first blank, the
  frontier just past the word, and halts there (see `Plumbing.ForwardWork`).
* `rewindWork Symbol (some none)` rewinds the head to the start, erasing every symbol it walks
  over.

On a word of length `l` the forward pass takes `l + 1` steps and the erasing rewind `l + 2` steps.
The head stays within the cells `-1, …, l`, so the machine runs in time `3 * (l + 1)` and space
`l + 2`; placed on tape `i` of `k` tapes, the remaining tapes contribute one cell each.

## Main results

* `Turing.MultiTapeTM.clearWork`: the one-tape machine that clears its tape.
* `Turing.MultiTapeTM.transformsTapes_clearWork`: `clearWork` replaces the word on its tape by the
  empty word.
* `Turing.MultiTapeTM.transformsTapes_clearWork_tapeEmb`: placed on tape `i` of a `k`-tape machine
  it does so on that tape and leaves every other tape unchanged.
-/

namespace Turing.MultiTapeTM

variable {k : ℕ} {Symbol : Type*} {input : List Symbol}

/-- The one-tape machine that clears its tape: it moves to the end of the word and erases it on
the way back. -/
public noncomputable def clearWork (Symbol : Type*) :
    MultiTapeTM 1 Symbol (Unit ⊕ RewindWorkState) :=
  (forwardWork Symbol).seq (rewindWork Symbol (some none))

/-- **The machine that clears its work tape** replaces the word on it by the empty word, in at most
`3 * (w.length + 1)` steps and `w.length + 2` cells. -/
public theorem transformsTapes_clearWork (w : List Symbol) :
    TransformsTapes (clearWork Symbol) (fun _ ws => ws 0 = w)
      (fun _ _ ws' emitted => ws' = (fun _ => []) ∧ emitted = [])
      (3 * (w.length + 1)) (w.length + 2) := by
  rw [transformsTapes_iff_transformsWithin]
  intro input ws out hws
  obtain rfl : ws = fun _ => w := funext fun x => Fin.fin_one_eq_zero x ▸ hws
  unfold clearWork
  -- both passes keep the head within `[-1, w.length]`, which has `w.length + 2` cells
  let S : Fin 1 → Finset ℤ := fun _ => .Icc (-1) w.length
  have hpos {State : Type} {tm : MultiTapeTM 1 Symbol State} {c₀ : Cfg 1 Symbol State input}
      {n : ℕ} (h : ∀ m, (tm.runFrom c₀ m).workTapePos 0 ∈ Set.Icc (-1 : ℤ) w.length) :
      ∀ c ∈ MultiTapeNTM.RunPath.ofDeterministic tm c₀ n, c ∈ MultiTapeNTM.inCells S := by
    rintro _ ⟨m, rfl⟩ i
    rw [Fin.fin_one_eq_zero i]
    exact Finset.mem_Icc.mpr (h m)
  -- the forward pass takes `w.length + 1` steps, the erasing rewind `w.length + 2`
  have r₀ : (forwardWork Symbol).TransformsWithin (wordsTapes input (fun _ => w) out)
      ⟨1, fun _ => tapeOfList w, fun _ => w.length, out⟩ (w.length + 1) S := by
    let p := MultiTapeNTM.RunPath.ofDeterministic (forwardWork Symbol)
      ((wordsTapes input (fun _ => w) out).cfg (some (forwardWork Symbol).q₀)) (w.length + 1)
    have hl : p.last = Tapes.cfg ⟨1, fun _ => tapeOfList w, fun _ => w.length, out⟩ none :=
      runFrom_forwardWork (input := input) 1 w out (zero_add _)
    have := SetRel.ReachesWithin.of_forall_mem p (hpos fun m =>
      Set.Icc_subset_Icc_left (by lia)
        (workTapePos_runFrom_forwardWork (input := input) 1 w out (Nat.zero_le w.length) m))
    rw [hl] at this
    exact this
  have r₁ : (rewindWork Symbol (some none)).TransformsWithin
      ⟨1, fun _ => tapeOfList w, fun _ => w.length, out⟩ (wordsTapes input (fun _ => []) out)
      (w.length + 2) S := by
    let p := MultiTapeNTM.RunPath.ofDeterministic (rewindWork Symbol (some none))
      (Tapes.cfg (⟨1, fun _ => tapeOfList w, fun _ => w.length, out⟩ : Tapes 1 Symbol input)
        (some (rewindWork Symbol (some none)).q₀)) (w.length + 2)
    have hl : p.last = (wordsTapes input (fun _ => []) out).cfg none := by
      rw [wordsTapes, tapeOfList_nil]
      exact runFrom_rewindWork_erase (input := input) 1 (tapeOfList w) out rfl
    have := SetRel.ReachesWithin.of_forall_mem p (hpos fun m =>
      workTapePos_runFrom_rewindWork (some none) (input := input) 1 (tapeOfList w) out rfl
        le_rfl m)
    rw [hl] at this
    exact this
  exact ⟨fun _ => [], [], ⟨rfl, rfl⟩, S, by simpa using (r₀.seq r₁).mono (by lia) fun _ => le_rfl,
    by simp [S]; lia⟩

/-! ### Clearing one of several work tapes -/

/-- **The machine that clears a work tape**, placed on tape `i` of a `k`-tape machine, replaces the
word on that tape by the empty word and leaves every other tape unchanged, in at most
`3 * (w.length + 1)` steps and `w.length + 1 + k` cells. -/
public theorem transformsTapes_clearWork_tapeEmb (i : Fin k) (w : List Symbol) :
    TransformsTapes ((clearWork Symbol).extendTapes (tapeEmb i)) (fun _ ws => ws i = w)
      (fun _ ws ws' emitted => ws' = Function.update ws i [] ∧ emitted = [])
      (3 * (w.length + 1)) (w.length + 1 + k) :=
  ((transformsTapes_clearWork (Symbol := Symbol) w).tapeEmb i).imp (fun _ _ h => h)
    (fun _ ws ws' _ _ ⟨v, ⟨hv, he⟩, hws'⟩ => ⟨by rw [hws', hv], he⟩) le_rfl
    (by have := i.pos; lia)

end Turing.MultiTapeTM
