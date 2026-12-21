/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module

public import Cslib.Computability.Machines.Turing.MultiTape.Combinators.Id
public import Cslib.Computability.Machines.Turing.MultiTape.Combinators.TransduceOutput
import Mathlib.Data.Set.Finite.List

/-!
# Complexity of Almost Constant Functions

A function `f : α → β` that is constant except for a finite number of arguments is computable in
constant time and zero space. Let `L` be the maximal length of the encodings of the exceptions.
The machine copies the first `L + 1` symbols of the encoded input (`takeInput`) and pipes them
through a transducer that stores them in its state and outputs the encoded value of `f` at the
end (`transduceOutput`). These `L + 1` symbols determine the value, since an input whose
encoding is longer than `L` is not an exception.

This result also holds for functions whose domain is already finite.

## Main results

* `Turing.MultiTapeTM.computableInTimeAndSpace_of_finite`: every function on a finite type is
  computable in constant time and zero space, relative to any encoding.
* `Turing.MultiTapeTM.computableInTimeAndSpace_of_exists_finite_ne`: every function that is
  constant except for a finite number of arguments is computable in constant time and zero
  space, relative to any encoding.
* `Turing.MultiTapeTM.computableInTimeAndSpace_of_const`: every constant function is computable
  in constant time and zero space, relative to any encoding.
* `Turing.MultiTapeTM.computableInTimeAndSpace_almostConstTime`,
  `Turing.MultiTapeTM.computableInTimeAndSpace_finiteFunTime` and
  `Turing.MultiTapeTM.computableInTimeAndSpace_const`: the same with explicit time bounds. A
  constant function needs no input, so its machine reads nothing and only outputs the value.
-/

namespace Turing.MultiTapeTM

open Cslib.Automata

section Take

variable {Symbol : Type*} {n : ℕ}

/-- The deterministic automaton that stores the first `n` symbols of its input in its state and
ignores the rest. Its state space is finite for a finite alphabet. -/
public def takeDA (n : ℕ) : DA {w : List Symbol // w.length ≤ n} Symbol where
  start := ⟨[], by simp⟩
  tr w b := if h : w.val.length < n then ⟨w.val ++ [b], by simp; omega⟩ else w

/-- From a stored word `w`, reading `x` stores the first `n` symbols of `w ++ x`. -/
public theorem takeDA_mtr (w : {w : List Symbol // w.length ≤ n}) (x : List Symbol) :
    ((takeDA n).mtr w x).val = (w.val ++ x).take n := by
  induction x generalizing w with
  | nil => simp [Cslib.FLTS.mtr, List.take_of_length_le w.property]
  | cons b x ih =>
    change ((takeDA n).mtr ((takeDA n).tr w b) x).val = _
    rw [ih]
    simp only [takeDA]
    split
    · simp
    · grind

/-- From the start, reading `x` stores the first `n` symbols of `x`. -/
public theorem takeDA_mtr_start (x : List Symbol) :
    ((takeDA n).mtr (takeDA n).start x).val = x.take n :=
  takeDA_mtr _ x

/-- The subsequential transducer that runs `takeDA n`, emits nothing on transitions, and outputs
`g` of the stored word at the end. -/
def takeTransducer {Out : Type*} (n : ℕ) (g : List Symbol → List Out) :
    SubsequentialTransducer {w : List Symbol // w.length ≤ n} Symbol Out :=
  { takeDA n with emit := fun _ _ => [], finalOut := fun w => g w.val }

lemma takeTransducer_eval {Out : Type*} (g : List Symbol → List Out) (x : List Symbol) :
    (takeTransducer n g).eval x = g (x.take n) := by
  suffices ∀ w x, (takeTransducer n g).evalFrom w x = g ((takeDA n).mtr w x).val by
    exact (this _ x).trans (congrArg g (takeDA_mtr_start x))
  intro w x
  induction x generalizing w with
  | nil => rfl
  | cons b x ih => exact ih _

end Take

section AlmostConstFun

variable {α β : Type*} {encIn : α ↪ List Bool} {encOut : β ↪ List Bool} {f : α → β}
  {S : Finset α} {out : List Bool}

open scoped Classical in
/-- The function `f`, transported along the encodings of its domain and codomain: it maps the
encoding of an element of `S` to the encoding of its value under `f`, and every other list to the
default output. -/
noncomputable def encodedFun (encIn : α ↪ List Bool) (encOut : β ↪ List Bool) (f : α → β)
    (S : Finset α) (out : List Bool) (p : List Bool) : List Bool :=
  if h : ∃ a ∈ S, encIn a = p then encOut (f h.choose) else out

@[simp]
lemma encodedFun_enc {a : α} (ha : a ∈ S) :
    encodedFun encIn encOut f S out (encIn a) = encOut (f a) := by
  have hex : ∃ a' ∈ S, encIn a' = encIn a := ⟨a, ha, rfl⟩
  rw [encodedFun, dite_eq_left_of_eq_true (eq_true hex), encIn.injective hex.choose_spec.2]

lemma length_encodedFun_le (p : List Bool) :
    (encodedFun encIn encOut f S out p).length ≤
      max out.length (S.sup fun a => (encOut (f a)).length) := by
  rw [encodedFun]
  split
  · next h => exact le_max_of_le_right (Finset.le_sup (f := fun a => (encOut (f a)).length)
      h.choose_spec.1)
  · exact le_max_left ..

/-- The first `L + 1` symbols of an encoded input determine the value of `f`, where `L` is the
maximal length of the encodings of the elements of `S`. -/
lemma encodedFun_take (h : ∀ a ∉ S, encOut (f a) = out) (a : α) :
    encodedFun encIn encOut f S out ((encIn a).take ((S.sup fun a => (encIn a).length) + 1)) =
      encOut (f a) := by
  have hle {a} (ha : a ∈ S) := Finset.le_sup (f := fun a => (encIn a).length) ha
  by_cases hlen : (encIn a).length ≤ S.sup fun a => (encIn a).length
  · rw [List.take_of_length_le (by omega)]
    by_cases ha : a ∈ S
    · exact encodedFun_enc ha
    · rw [encodedFun, dite_eq_right_of_eq_false (eq_false ?_), h a ha]
      rintro ⟨a', ha', heq⟩
      exact ha (encIn.injective heq ▸ ha')
  · have ha : a ∉ S := fun ha => hlen (hle ha)
    rw [encodedFun, dite_eq_right_of_eq_false (eq_false ?_), h a ha]
    rintro ⟨a', ha', heq⟩
    have := congrArg List.length heq
    grind [hle ha']

/-- A constant time bound for computing `f`: copying at most `L + 1` input symbols, where `L` is
the maximal length of the encodings of the elements of `S`, and then emitting the output. -/
@[expose]
public def almostConstTime (encIn : α ↪ List Bool) (encOut : β ↪ List Bool) (f : α → β)
    (S : Finset α) (out : List Bool) : ℕ :=
  (S.sup fun a => (encIn a).length) + 2 + max out.length (S.sup fun a => (encOut (f a)).length)

end AlmostConstFun

section Results

variable {α β : Type*} {encIn : α ↪ List Bool} {encOut : β ↪ List Bool}

/-- Every function whose encoded output is constant outside of a finite set is computable in time
`almostConstTime` and zero space. -/
public theorem computableInTimeAndSpace_almostConstTime
    (f : α → β) (S : Finset α) (out : List Bool) (h : ∀ a ∉ S, encOut (f a) = out) :
    ComputableInTimeAndSpace f encIn encOut
      (fun _ => almostConstTime encIn encOut f S out) (fun _ => 0) := by
  set n := (S.sup fun a => (encIn a).length) + 1
  have := (List.finite_length_le Bool n).to_subtype
  refine ((computableInTimeAndSpace_take encIn n).transduceOutput_add
    (takeTransducer n (encodedFun encIn encOut f S out)) (by simp [takeTransducer])
    (fun _ => length_encodedFun_le _) fun a => ?_).mono (fun a => ?_) fun _ => le_rfl
  · rw [takeTransducer_eval, Cslib.Encoding.encBits_apply, id, List.take_take, min_self]
    exact encodedFun_take h a
  · simp only [almostConstTime]
    omega

/-- Every almost constant function is computable in constant time and zero space. -/
public theorem computableInTimeAndSpace_of_exists_finite_ne
    {f : α → β} (h : ∃ b : β, {a : α | f a ≠ b}.Finite) :
    ∃ c, ComputableInTimeAndSpace f encIn encOut (fun _ => c) (fun _ => 0) := by
  obtain ⟨b, hb⟩ := h
  refine ⟨_, computableInTimeAndSpace_almostConstTime f hb.toFinset (encOut b) ?_⟩
  intro a ha
  simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_not] at ha
  rw [ha]

/-- Every constant function is computable in time `|encOut b| + 1` and zero space: the machine
reads no input and a single-state transducer outputs `encOut b` at the end. -/
public theorem computableInTimeAndSpace_const (b : β) :
    ComputableInTimeAndSpace (Function.const α b) encIn encOut
      (fun _ => (encOut b).length + 1) (fun _ => 0) := by
  have := (List.finite_length_le Bool 0).to_subtype
  exact ((computableInTimeAndSpace_take encIn 0).transduceOutput_add
    (takeTransducer 0 fun _ => encOut b) (by simp [takeTransducer]) (l := (encOut b).length)
    (fun _ => le_rfl) fun _ => takeTransducer_eval _ _).mono
    (fun _ => by omega) fun _ => le_rfl

/-- Every constant function is computable in constant time and zero space. -/
public theorem computableInTimeAndSpace_of_const (b : β) :
    ∃ c, ComputableInTimeAndSpace (Function.const α b) encIn encOut
      (fun _ => c) (fun _ => 0) :=
  ⟨_, computableInTimeAndSpace_const b⟩

/-- A constant time bound for functions on a finite type. -/
@[expose]
public noncomputable def finiteFunTime {α β : Type*} [Finite α] (encIn : α ↪ List Bool)
    (encOut : β ↪ List Bool) (f : α → β) : ℕ :=
  haveI := Fintype.ofFinite α
  almostConstTime encIn encOut f Finset.univ []

/-- Every function on a finite type is computable in time `finiteFunTime` and zero space. -/
public theorem computableInTimeAndSpace_finiteFunTime {α β : Type*} [Finite α]
    {encIn : α ↪ List Bool} {encOut : β ↪ List Bool} (f : α → β) :
    ComputableInTimeAndSpace f encIn encOut
      (fun _ => finiteFunTime encIn encOut f) (fun _ => 0) :=
  computableInTimeAndSpace_almostConstTime f (@Finset.univ α (Fintype.ofFinite α)) []
    fun a ha => absurd (@Finset.mem_univ α (Fintype.ofFinite α) a) ha

/-- Every function on a finite type is computable in constant time and zero space. -/
public theorem computableInTimeAndSpace_of_finite {α β : Type*} [Finite α]
    {encIn : α ↪ List Bool} {encOut : β ↪ List Bool}
    (f : α → β) :
    ∃ c, ComputableInTimeAndSpace f encIn encOut (fun _ => c) (fun _ => 0) :=
  ⟨_, computableInTimeAndSpace_finiteFunTime f⟩

end Results

end Turing.MultiTapeTM
