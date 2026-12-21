/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module

public import Cslib.Computability.Machines.Turing.MultiTape.Deterministic
import Mathlib.Basic.Finite.Prod
import Mathlib.Basic.Finite.Sum
import Mathlib.Data.Fintype.Option

/-!
# Ignoring a fixed input prefix

Given a machine `tm`, `tm.skipInputPrefix n` runs it on the suffix following the first
`n` input symbols. The prefix may contain any symbols of the input alphabet.

## Main results

* `Turing.MultiTapeTM.ComputesInTimeAndSpace.skipInputPrefix`: skipping a prefix of length
  `n` multiplies the time bound by `3 ^ n` and preserves the space bound.

For each extra symbol, the simulator represents virtual position `p` by physical position `p`.
It checks the left boundary, moves right to read the suffix and perform a simulated step,
then moves left to restore the position convention. Only the middle step uses work tapes.
-/

namespace Turing.MultiTapeTM

namespace SkipInputPrefix

variable {k : ℕ} {Q Symbol : Type*} {input : List Symbol}

/-- The three phases check the left boundary, execute the original transition with the
boundary flag, and restore the head position with the next state (possibly halted). -/
private abbrev State (Q : Type*) := Q ⊕ (Q × Bool) ⊕ Option Q

private def move (dir : SignType) (q : Option (State Q)) : Action k Symbol (State Q) :=
  ⟨dir, fun _ => (none, 0), none, q⟩

private noncomputable def skip (tm : MultiTapeTM k Symbol Q) : MultiTapeTM k Symbol (State Q) :=
  ofTr (.inl tm.q₀) fun q inp work =>
    match q with
    | .inl q => move 1 (some (.inr (.inl (q, inp.isNone))))
    | .inr (.inl (q, left)) =>
      let a := tm.tr q (if left then none else inp) work
      ⟨if left && a.inputTape == .neg then 0 else a.inputTape,
        a.workTapes, a.output, some (.inr (.inr a.state))⟩
    | .inr (.inr q) => move (-1) (q.map .inl)

private def lift (b : Symbol) (c : Cfg k Symbol Q input) : Cfg k Symbol (State Q) (b :: input) :=
  ⟨c.state.map .inl, c.inputPos.castSucc, c.workTapes, c.workTapePos, c.output⟩

private lemma left_iff (b : Symbol) (c : Cfg k Symbol Q input) :
    (lift b c).inputSymbol.isNone = decide (c.inputPos.val = 0) := by
  by_cases h : c.inputPos.val = 0
  · rw [inputSymbol_eq_none_of_boundary (cfg := lift b c) (.inl h)]
    simp [h]
  · rw [inputSymbolInner (c.inputPos.val - 1) (by simp [lift]; omega)
      (by simp; omega)]
    simp [h]

private lemma read_eq (b : Symbol) (c : Cfg k Symbol Q input)
    (d : Cfg k Symbol (State Q) (b :: input)) (hd : d.inputPos.val = c.inputPos.val + 1) :
    (if (lift b c).inputSymbol.isNone then none else d.inputSymbol) = c.inputSymbol := by
  rw [left_iff]
  by_cases h : c.inputPos.val = 0
  · simp [h, inputSymbol_eq_none_of_boundary (cfg := c) (.inl h)]
  by_cases hr : c.inputPos.val = input.length + 1
  · rw [inputSymbol_eq_none_of_boundary (cfg := c) (.inr hr),
      inputSymbol_eq_none_of_boundary (cfg := d) (.inr (by simp [hd, hr]))]
    simp
  rw [inputSymbolInner (cfg := c) (c.inputPos.val - 1) (by omega) (by omega),
    inputSymbolInner (cfg := d) (c.inputPos.val - 1 + 1) (by omega) (by simp; omega)]
  simp [h]

private lemma pos_eq (p : Fin (input.length + 2)) (dir : SignType) :
    moveInputPos (moveInputPos (moveInputPos p.castSucc 1)
      (if decide (p.val = 0) && dir == .neg then 0 else dir)) (-1) =
      (moveInputPos p dir).castSucc := by
  apply Fin.ext
  have move (d : SignType) := val_moveInputPos_eq (moveInputPos p.castSucc .pos) d
  have back (d : SignType) :=
    val_moveInputPos_eq (moveInputPos (moveInputPos p.castSucc .pos) d) .neg
  have forward := val_moveInputPos_eq p.castSucc .pos
  have orig := val_moveInputPos_eq p dir
  change (moveInputPos (moveInputPos (moveInputPos p.castSucc .pos)
    (if decide (p.val = 0) && dir == .neg then .zero else dir)) .neg).val = _
  split <;> rename_i h
  · obtain ⟨hp, rfl⟩ : p = 0 ∧ dir = .neg := by simpa using h
    subst p
    rfl
  · specialize move dir
    specialize back dir
    cases dir <;> simp [SignType.cast] at * <;> omega

private lemma cycle (tm : MultiTapeTM k Symbol Q) (b : Symbol) (c : Cfg k Symbol Q input) :
    let step := (skip tm).step (input := b :: input)
    (step (lift b c)).workTapePos = c.workTapePos ∧
    (step (step (lift b c))).workTapePos = (tm.step c).workTapePos ∧
    step (step (step (lift b c))) = lift b (tm.step c) := by
  dsimp only
  cases h : c.state with
  | none =>
    have hh : (lift b c).state = none := by simp [lift, h]
    simp only [step_of_halt hh, step_of_halt h]
    exact ⟨rfl, rfl, trivial⟩
  | some q =>
    let d := (skip tm).step (lift b c)
    have hd : d = ⟨some (.inr (.inl (q, (lift b c).inputSymbol.isNone))),
        moveInputPos c.inputPos.castSucc 1, c.workTapes, c.workTapePos, c.output⟩ := by
      unfold d
      rw [step_of_state (q := .inl q) (by simp [lift, h])]
      simp [skip, move, Action.apply, lift]
    have hr := read_eq b c d (by
      rw [hd]
      change (moveInputPos c.inputPos.castSucc .pos).val = _
      rw [moveInputPos_pos_of_ne_right _ (by simp; omega)]
      rfl)
    rw [hd] at hr
    unfold d at hd
    rw [hd, step_of_state h, step_of_state rfl]
    simp only [skip, tr_ofTr, hr]
    rw [step_of_state rfl]
    simp only [left_iff, tr_ofTr, move, Action.apply, pos_eq]
    simp only [SignType.coe_zero, add_zero, Option.toList_none, List.append_nil, true_and]
    exact ⟨rfl, rfl⟩

private lemma run (tm : MultiTapeTM k Symbol Q) (b : Symbol) (c : Cfg k Symbol Q input) (n : ℕ) :
    (skip tm).runFrom (lift b c) (3 * n) = lift b (tm.runFrom c n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold runFrom at *
    rw [Nat.mul_succ, Nat.add_comm, Function.iterate_add_apply, ih,
      Function.iterate_succ_apply' (f := tm.step)]
    exact (cycle tm b _).2.2

private theorem computes {tm : MultiTapeTM k Symbol Q} {out : List Symbol} {t s : ℕ}
    (h : tm.ComputesInTimeAndSpace input out t s) (b : Symbol) :
    (skip tm).ComputesInTimeAndSpace (b :: input) out (3 * t) s := by
  obtain ⟨p, hp, halt, hout, ht, hs⟩ := computesInTimeAndSpace_iff_exists_runPath.mp h
  let q := MultiTapeNTM.RunPath.ofDeterministic (skip tm) (lift b p.head) (3 * p.length)
  have last : q.last = lift b p.last := by
    rw [runPath_last_eq_runFrom (tm := tm) p]
    exact run tm b p.head p.length
  apply computesInTimeAndSpace_iff_exists_runPath.mpr
  refine ⟨q, ?_, by simp [last, lift, show p.last.state = none from halt, Cfg.Halted],
    by rw [last]; exact hout, Nat.mul_le_mul_left 3 ht, ?_⟩
  · change lift b p.head = _
    rw [hp]
    rfl
  apply le_trans _ hs
  apply MultiTapeNTM.RunPath.space_le_of_workTapePos
  rintro _ ⟨i, rfl⟩
  have hi : i.val ≤ 3 * p.length := Nat.lt_succ_iff.mp i.isLt
  -- The first two configurations of each cycle have the old work head positions.
  -- The third already has those of the next simulated configuration.
  let n := i.val / 3
  have hn : n ≤ p.length := by unfold n; omega
  change ∃ d ∈ p, ((skip tm).runFrom (lift b p.head) i.val).workTapePos = d.workTapePos
  have mem (j : ℕ) (hj : j ≤ p.length) : tm.runFrom p.head j ∈ p :=
    ⟨⟨j, by omega⟩, runPath_apply_eq_runFrom p _⟩
  have cases' : i.val = 3 * n ∨ i.val = 3 * n + 1 ∨ i.val = 3 * n + 2 := by
    unfold n
    omega
  rcases cases' with hi' | hi' | hi'
  · exact ⟨_, mem n hn, by rw [hi', run]; rfl⟩
  · refine ⟨_, mem n hn, ?_⟩
    rw [hi', runFrom, Function.iterate_succ_apply', ← runFrom, run]
    exact (cycle tm b _).1
  · refine ⟨_, mem (n + 1) (by omega), ?_⟩
    rw [hi', runFrom, Function.iterate_succ_apply', Function.iterate_succ_apply',
      ← runFrom, run]
    unfold runFrom
    rw [Function.iterate_succ_apply']
    exact (cycle tm b _).2.1

/-- Control states for a stack of `n` one-symbol simulators. -/
public def States (Q : Type*) : ℕ → Type _ :=
  Nat.rec Q (fun _ R => State R)

public instance (n : ℕ) [Finite Q] : Finite (States Q n) := by
  induction n with
  | zero => exact (inferInstance : Finite Q)
  | succ n ih =>
    change Finite (State (States Q n))
    infer_instance

end SkipInputPrefix

variable {k : ℕ} {Q Symbol : Type*}

/-- Simulate `tm` on the suffix after the first `n` input symbols. -/
public noncomputable def skipInputPrefix (tm : MultiTapeTM k Symbol Q) (n : ℕ) :
    MultiTapeTM k Symbol (SkipInputPrefix.States Q n) :=
  Nat.rec (motive := fun i => MultiTapeTM k Symbol (SkipInputPrefix.States Q i))
    tm (fun _ m => SkipInputPrefix.skip m) n

/-- Ignoring a prefix preserves the output and work space, with three simulation steps
per original step for each skipped symbol. -/
public theorem ComputesInTimeAndSpace.skipInputPrefix {tm : MultiTapeTM k Symbol Q}
    {input output : List Symbol} {t s : ℕ} (h : tm.ComputesInTimeAndSpace input output t s)
    (w : List Symbol) :
    (tm.skipInputPrefix w.length).ComputesInTimeAndSpace (w ++ input) output
      (3 ^ w.length * t) s := by
  induction w with
  | nil =>
    change tm.ComputesInTimeAndSpace input output (3 ^ 0 * t) s
    simpa using h
  | cons b w ih =>
    rw [List.length_cons, pow_succ', mul_assoc]
    exact SkipInputPrefix.computes ih b

end Turing.MultiTapeTM
