/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module

public import Cslib.Computability.Machines.Turing.MultiTape.Plumbing.TransformsTapes

/-!
# Repeating a machine until a tape goes blank

`repeatUntilBlank i tm` runs `tm` repeatedly. After each round it reads the cell under the head of
work tape `i` and halts if that cell is blank. Each round of a `Turing.MultiTapeTM.TransformsTapes`
specification ends with every head on the first cell of its word, so the loop halts exactly when
the word on tape `i` is empty. The body always runs at least once.

## Main results

* `Turing.MultiTapeTM.transformsTapes_repeatUntilBlank`: a loop invariant preserved by every round
  gives a specification of `repeatUntilBlank i tm`, with time bound `(rounds + 1) * (t + 1)` and
  space bound `2 * k * s + k`.
-/

namespace Turing.MultiTapeTM

variable {k : ℕ} {Symbol State : Type*} {input : List Symbol}

/-- The test of tape `i`: it halts if the cell under the head of tape `i` is blank and otherwise
stays in its only state, moving no head. -/
public def RepeatUntilBlank.blankTest (i : Fin k) : MultiTapeTM k Symbol Unit :=
  ofTr () fun _ _ work =>
    { inputTape := 0, workTapes := fun _ => (none, 0), output := none,
      state := (work i).map fun _ => () }

/-- `tm` combined with the test of tape `i`: halting of `tm` goes to the test, which halts the loop
if the cell under the head of tape `i` is blank and otherwise restarts `tm`. -/
public noncomputable abbrev repeatUntilBlank (i : Fin k) (tm : MultiTapeTM k Symbol State) :
    MultiTapeTM k Symbol (State ⊕ Unit) :=
  combine tm (RepeatUntilBlank.blankTest i) (handOver ()) (Option.map fun _ => .inl tm.q₀)
    (.inl tm.q₀)

namespace RepeatUntilBlank

variable {i : Fin k} {tm : MultiTapeTM k Symbol State}

/-- From the test on a `wordsCfg` configuration, the machine halts if the word on tape `i` is empty
and otherwise restarts `tm`, leaving the words unchanged. -/
lemma step_check (ws : Fin k → List Symbol) (out : List Symbol) :
    (repeatUntilBlank i tm).step (wordsCfg input (some (.inr ())) ws out) =
      wordsCfg input (if ws i = [] then none else some (.inl tm.q₀)) ws out := by
  rw [step_of_state rfl]
  refine Cfg.ext ?_ ?_ ?_ ?_ ?_ <;> cases h : ws i <;>
    simp [repeatUntilBlank, combine, adaptedTr, blankTest, Cfg.workTapeSymbols, tapeOfList_zero,
      wordsCfg, Action.apply, SignType.cast, h]

/-- One round of the loop. If `tm` transforms words satisfying `P` within `t` steps and `s` cells,
then from `tm`'s initial state on such words `w` the loop reaches the words `w'` that `tm` leaves
in at most `t + 1` steps with its heads within `[-s, s]`: the running steps of `tm`, and then
reading tape `i`, which halts the loop if `w' i` is empty and otherwise starts the next round. -/
lemma exists_round {P : (input : List Symbol) → (Fin k → List Symbol) → Prop}
    {Q : (input : List Symbol) → (Fin k → List Symbol) → (Fin k → List Symbol) →
      List Symbol → Prop} {t s : ℕ}
    (h : TransformsTapes tm P Q t s) {w : Fin k → List Symbol} (out : List Symbol)
    (hP : P input w) :
    ∃ w' e, Q input w w' e ∧ ((repeatUntilBlank i tm).stepRel input).ReachesWithin
      {c | c.HeadsWithin fun _ => window s} (wordsCfg input (some (.inl tm.q₀)) w out)
      (wordsCfg input (if w' i = [] then none else some (.inl tm.q₀)) w' (out ++ e)) (t + 1) := by
  obtain ⟨w', e, hQ, p, hhead, hlast, htime, hspace⟩ := h input w out hP
  -- the heads of `tm` stay within `[-s, s]`, and reading tape `i` moves none of them
  have hwin := MultiTapeNTM.RunPath.inWindow_of_space_le (p := p) (by simp [hhead]) hspace
  have hp : (tm.stepRel input).ReachesWithin {c | c.HeadsWithin fun _ => window s} _ _ t :=
    ⟨p, hhead, hlast, htime, hwin⟩
  refine ⟨w', e, hQ, ((MultiTapeNTM.reachesWithin_runningStepRel hp rfl).map
    (combineLeftHom (handOver_some _)) fun _ h => h).tail ?_ fun _ => by simp [mem_window]⟩
  simp [step_check]

end RepeatUntilBlank

open RepeatUntilBlank in
/-- Let `P n` be a loop invariant after `n` rounds, on the words on the tapes and the word emitted
so far. If each round `n < rounds` takes `P n` to `P (n + 1)` and leaves tape `i` non-empty, and
the round after that takes `P rounds` to `R` and empties tape `i`, then `repeatUntilBlank i tm`
takes `P 0` to `R`.

Each of the `rounds + 1` rounds takes at most `t + 1` steps. No head leaves `[-s, s]`, since every
round starts with all heads at cell `0` and uses at most `s` cells. -/
public theorem transformsTapes_repeatUntilBlank (i : Fin k) {tm : MultiTapeTM k Symbol State}
    {P : ℕ → (input : List Symbol) → (Fin k → List Symbol) → List Symbol → Prop}
    {R : (input : List Symbol) → (Fin k → List Symbol) → List Symbol → Prop} {rounds t s : ℕ}
    (hround : ∀ n < rounds, ∀ emitted, TransformsTapes tm (fun input ws => P n input ws emitted)
      (fun input _ ws' e => P (n + 1) input ws' (emitted ++ e) ∧ ws' i ≠ []) t s)
    (hstop : ∀ emitted, TransformsTapes tm (fun input ws => P rounds input ws emitted)
      (fun input _ ws' e => R input ws' (emitted ++ e) ∧ ws' i = []) t s) :
    TransformsTapes (repeatUntilBlank i tm) (fun input ws => P 0 input ws [])
      (fun input _ ws' emitted => R input ws' emitted)
      ((rounds + 1) * (t + 1)) (2 * k * s + k) := by
  intro input ws out hP0
  rw [show (repeatUntilBlank i tm).q₀ = .inl tm.q₀ from rfl]
  set start := wordsCfg (State := State ⊕ Unit) input (some (.inl tm.q₀)) ws out
    with hstart
  -- after `n ≤ rounds` rounds, the loop is back in `tm`'s initial state within `n * (t + 1)`
  -- steps, with its heads within `[-s, s]` and `P n` holding
  have hrec : ∀ n ≤ rounds, ∃ (wsn : Fin k → List Symbol) (acc : List Symbol),
      ((repeatUntilBlank i tm).stepRel input).ReachesWithin
        {c | c.HeadsWithin fun _ => window s} start
        (wordsCfg input (some (.inl tm.q₀)) wsn (out ++ acc)) (n * (t + 1)) ∧
      P n input wsn acc := by
    intro n hn
    induction n with
    | zero =>
      refine ⟨ws, [], ?_, hP0⟩
      rw [List.append_nil]
      exact (SetRel.ReachesWithin.refl fun _ => by simp [hstart, mem_window]).mono
        (Nat.zero_le _) subset_rfl
    | succ n ih =>
      obtain ⟨wsn, acc, hp, hPn⟩ := ih (by lia)
      obtain ⟨wsn', e, hQ, hq⟩ := exists_round (hround n (by lia) acc) (out ++ acc) hPn
      rw [ite_eq_right hQ.2, List.append_assoc] at hq
      exact ⟨wsn', acc ++ e, (hp.trans hq).mono (by lia) subset_rfl, hQ.1⟩
  -- the last round halts the loop
  obtain ⟨wsLast, acc, hp, hPlast⟩ := hrec rounds le_rfl
  obtain ⟨ws', e, hQ, hq⟩ := exists_round (hstop acc) (out ++ acc) hPlast
  rw [ite_eq_left hQ.2, List.append_assoc] at hq
  obtain ⟨p, hh, hl, ht, hwin⟩ := SetRel.reachesWithin_iff_exists_relSeries.mp (hp.trans hq)
  exact ⟨ws', acc ++ e, hQ.1, p, hh, hl, by simp [MultiTapeNTM.RunPath.time]; lia,
    (MultiTapeNTM.RunPath.InWindow.space_le hwin).trans (by lia)⟩

end Turing.MultiTapeTM
