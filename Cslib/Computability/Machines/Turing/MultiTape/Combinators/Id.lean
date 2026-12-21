/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module

public import Cslib.Computability.Encoding.Basic
public import Cslib.Computability.Machines.Turing.MultiTape.Deterministic

/-!
# Complexity of the identity function and of input prefixes

A machine with a single state and no work tapes scans the input from left to right, copying each
symbol to the output tape, and halts on the blank at the right end of the input. On input `w` it
outputs `w` after `w.length + 1` steps, and having no work tapes it uses zero space.

Counting the copied symbols in its state, the machine can also stop after the first `n` symbols.
It then outputs `w.take n` after at most `n + 1` steps, independently of the length of `w`.

## Main results

* `Turing.MultiTapeTM.computableInTimeAndSpace_id`: the identity is computable in one step per
  input symbol and zero space.
* `Turing.MultiTapeTM.computableInTimeAndSpace_take`: the first `n` symbols of the encoded input
  are computable in at most `n + 1` steps and zero space.
-/

namespace Turing.MultiTapeTM

variable {Symbol : Type*} {input : List Symbol}

/-- The copy machine: a single state and no work tapes. It copies every input symbol to the output
tape while moving right, and halts on reading the blank at the right end of the input. -/
def copy : MultiTapeTM 0 Symbol Unit :=
  ofTr () fun _ s _ =>
    match s with
    | some b => { inputTape := 1, workTapes := Fin.elim0, output := some b, state := some () }
    | none => { inputTape := 0, workTapes := Fin.elim0, output := none, state := none }

namespace Copy

/-- The configuration of a copy machine in state `q` after copying the first `n` input symbols
to the output: the input head is over cell `n + 1` (capped at the right end marker) and there are
no work tapes. `input` is explicit because it only occurs in the type. -/
def cfg {State : Type*} (input : List Symbol) (q : Option State) (n : ℕ) :
    Cfg 0 Symbol State input :=
  ⟨q, ⟨min (n + 1) (input.length + 1), by omega⟩, fun _ _ => none, fun _ => 0, input.take n⟩

/-- Over an input symbol, the copy machine emits it and moves right. -/
lemma step_scan {n : ℕ} (hn : n < input.length) :
    copy.step (cfg input (some ()) n) = cfg input (some ()) (n + 1) := by
  have hsym : (cfg input (some ()) n).inputSymbol = some input[n] :=
    inputSymbolInner n (by simp [cfg]; omega) hn
  rw [step_of_state rfl, hsym, copy, tr_ofTr]
  apply Cfg.ext_zero_tapes (by rfl)
  · simp [cfg, moveInputPos]
    grind
  · simp only [cfg, Action.apply, Option.toList_some]
    grind [List.take_add_one]

/-- On the blank at the right end of the input, the copy machine halts in place. -/
lemma step_halt :
    copy.step (cfg input (some ()) input.length) = cfg input none input.length := by
  have hsym : (cfg input (some ()) input.length).inputSymbol = none :=
    inputSymbol_eq_none_of_boundary (Or.inr (by simp [cfg]))
  rw [step_of_state rfl, hsym, copy, tr_ofTr]
  apply Cfg.ext_zero_tapes <;> simp [cfg, Action.apply]

/-- After `n ≤ input.length` steps, the copy machine has copied the first `n` input symbols. -/
lemma runFrom_scan (n : ℕ) (hn : n ≤ input.length) :
    copy.runFrom (copy.initCfg input) n = cfg input (some ()) n := by
  induction n with
  | zero => exact Cfg.ext_zero_tapes rfl rfl rfl
  | succ n ih =>
    rw [runFrom, Function.iterate_succ_apply', ← runFrom, ih (by omega), step_scan (by omega)]

/-- The complete run: after `input.length + 1` steps the copy machine has halted with the input
copied to the output. -/
lemma runFrom_full (input : List Symbol) :
    copy.runFrom (copy.initCfg input) (input.length + 1) = cfg input none input.length := by
  rw [runFrom, Function.iterate_succ_apply', ← runFrom, runFrom_scan _ le_rfl, step_halt]

/-- The copy machine outputs its input unchanged, in `input.length + 1` steps and zero space. -/
theorem computesInTimeAndSpace (input : List Symbol) :
    ComputesInTimeAndSpace copy input input (input.length + 1) 0 := by
  have hhalt := congrArg Cfg.state (runFrom_full input)
  exact ⟨⟨input.length + 1, hhalt, by rw [runFrom_full]; simp [cfg]⟩,
    runsInTime_of_halted hhalt, by simp⟩

end Copy

/-- The machine that copies the first `n` input symbols to the output tape, or the whole input if
it is shorter, and halts. Its state counts the symbols copied so far. It has no work tapes. -/
def takeInput (n : ℕ) : MultiTapeTM 0 Symbol (Fin (n + 1)) :=
  ofTr 0 fun i s _ =>
    if h : i.val < n ∧ s.isSome then
      { inputTape := 1, workTapes := Fin.elim0, output := s, state := some ⟨i.val + 1, by omega⟩ }
    else { inputTape := 0, workTapes := Fin.elim0, output := none, state := none }

namespace TakeInput

open Copy

variable {n : ℕ}

/-- Before the `n`-th input symbol, the machine copies it and moves right. -/
lemma step_scan {i : ℕ} (hn : i < n) (hi : i < input.length) :
    (takeInput n).step (cfg input (some (⟨i, by omega⟩ : Fin (n + 1))) i) =
      cfg input (some ⟨i + 1, by omega⟩) (i + 1) := by
  have hsym : (cfg input (some (⟨i, by omega⟩ : Fin (n + 1))) i).inputSymbol = some input[i] :=
    inputSymbolInner i (by simp [cfg]; omega) hi
  rw [step_of_state rfl, hsym, takeInput, tr_ofTr]
  simp only [hn, Option.isSome_some, and_self, ↓reduceDIte]
  apply Cfg.ext_zero_tapes (by simp [cfg, Action.apply])
  · simp [cfg, moveInputPos]
    grind
  · simp only [cfg, Action.apply, Option.toList_some]
    grind [List.take_add_one]

/-- After copying `n` symbols or the whole input, the machine halts in place. -/
lemma step_halt :
    (takeInput n).step
        (cfg input (some (⟨min n input.length, by omega⟩ : Fin (n + 1))) (min n input.length)) =
      cfg input none (min n input.length) := by
  have hstop : ¬ (min n input.length < n ∧ (cfg input (some (⟨min n input.length, by omega⟩ :
      Fin (n + 1))) (min n input.length)).inputSymbol.isSome) := by
    rintro ⟨hlt, hsome⟩
    rw [inputSymbol_eq_none_of_boundary (Or.inr (by simp [cfg]; omega))] at hsome
    simp at hsome
  rw [step_of_state rfl, takeInput, tr_ofTr]
  simp only [hstop, ↓reduceDIte]
  apply Cfg.ext_zero_tapes <;> simp [cfg, Action.apply]

/-- After `i` steps, the machine has copied the first `i` input symbols. -/
lemma runFrom_scan (i : ℕ) (hi : i ≤ min n input.length) :
    (takeInput n).runFrom ((takeInput n).initCfg input) i = cfg input (some ⟨i, by omega⟩) i := by
  induction i with
  | zero => exact Cfg.ext_zero_tapes rfl rfl rfl
  | succ i ih =>
    rw [runFrom, Function.iterate_succ_apply', ← runFrom, ih (by omega), step_scan (by omega)
      (by omega)]

/-- The machine outputs the first `n` input symbols in at most `n + 1` steps and zero space. -/
theorem computesInTimeAndSpace (n : ℕ) (input : List Symbol) :
    (takeInput n).ComputesInTimeAndSpace input (input.take n) (min n input.length + 1) 0 := by
  have hrun : (takeInput n).runFrom ((takeInput n).initCfg input) (min n input.length + 1) =
      cfg input none (min n input.length) := by
    rw [runFrom, Function.iterate_succ_apply', ← runFrom, runFrom_scan _ le_rfl, step_halt]
  have hhalt := congrArg Cfg.state hrun
  exact ⟨⟨_, hhalt, by rw [hrun]; simp [cfg]⟩, runsInTime_of_halted hhalt, by simp⟩

end TakeInput

variable {α : Type*}

/-- The identity function is computable in one step per input symbol and zero space. -/
public theorem computableInTimeAndSpace_id {enc : α ↪ List Bool} :
    ComputableInTimeAndSpace (id : α → α) enc enc
      (fun a => (enc a).length + 1) (fun _ => 0) :=
  ⟨0, Unit, inferInstance, copy, fun a ↦ Copy.computesInTimeAndSpace (enc a)⟩

/-- The first `n` symbols of the encoded input are computable in at most `n + 1` steps and zero
space. -/
public theorem computableInTimeAndSpace_take (enc : α ↪ List Bool) (n : ℕ) :
    ComputableInTimeAndSpace (fun a => (enc a).take n) enc Cslib.Encoding.encBits
      (fun _ => n + 1) 0 :=
  ⟨0, Fin (n + 1), inferInstance, takeInput n, fun a ↦
    (TakeInput.computesInTimeAndSpace n (enc a)).mono (by dsimp only; omega) le_rfl⟩

end Turing.MultiTapeTM
