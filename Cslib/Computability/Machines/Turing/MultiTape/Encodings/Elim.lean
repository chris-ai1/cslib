/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module

public import Cslib.Computability.Machines.Turing.MultiTape.Encodings.List
public import Cslib.Computability.Machines.Turing.MultiTape.Encodings.Sum
import Cslib.Computability.Machines.Turing.MultiTape.Combinators.Match

/-!
# Case analysis on encoded data

The branch computations receive the encoding of their payload. Only the selected branch
runs. For a dependent pair with finite index type, the longest delimited index bounds the
prefix needed to choose a branch.

## Main results

* `ComputableInTimeAndSpace.sum_elim` and `ComputableInTimeAndSpace.option_elim` skip one
  tag bit before simulating the payload computation.
* `ComputableInTimeAndSpace.list_cases` uses the nonempty list code directly as the
  encoding of a head-tail pair.
* `ComputableInTimeAndSpace.sigma_elim` selects a computation by the first component and
  runs it on the second component with its index-specific encoding.
-/

namespace Turing.MultiTapeTM

open Cslib.Encoding

variable {α β γ : Type*}

variable {enc₁ : α ↪ List Bool} {enc₂ : β ↪ List Bool} {encOut : γ ↪ List Bool}

/-- The first bit of a sum code selects the right branch. -/
public theorem computableInTimeAndSpace_sum_isRight :
    ComputableInTimeAndSpace (Sum.isRight : α ⊕ β → Bool) (encSum enc₁ enc₂) encBool
      (fun _ => 2) 0 :=
  (computableInTimeAndSpace_take (encSum enc₁ enc₂) 1).congr_out (by intro x; cases x <;> rfl)

/-- Eliminate a sum using computations on its two payload types. -/
public theorem ComputableInTimeAndSpace.sum_elim {f : α → γ} {g : β → γ}
    {tf sf : α → ℕ} {tg sg : β → ℕ}
    (hf : ComputableInTimeAndSpace f enc₁ encOut tf sf)
    (hg : ComputableInTimeAndSpace g enc₂ encOut tg sg) :
    ∃ k, ComputableInTimeAndSpace (Sum.elim f g) (encSum enc₁ enc₂) encOut
      (fun x => 3 * Sum.elim tf tg x + 6) (fun x => Sum.elim sf sg x + k) := by
  have hc := computableInTimeAndSpace_sum_isRight (enc₁ := enc₁) (enc₂ := enc₂)
  let right (x : {x : α ⊕ β // x.isRight = true}) := x.val.getRight x.property
  let left (x : {x : α ⊕ β // x.isRight = false}) :=
    x.val.getLeft (Sum.isRight_eq_false.mp x.property)
  have hr := hg.skipInputPrefix [true] right
    (encIn := (Function.Embedding.subtype (fun x : α ⊕ β => x.isRight = true)).trans
      (encSum enc₁ enc₂)) (by rintro ⟨x | x, h⟩ <;> first | rfl | contradiction)
  have hl := hf.skipInputPrefix [false] left
    (encIn := (Function.Embedding.subtype (fun x : α ⊕ β => x.isRight = false)).trans
      (encSum enc₁ enc₂)) (by rintro ⟨x | x, h⟩ <;> first | rfl | contradiction)
  obtain ⟨k, h⟩ := hc.dite hr hl
  refine ⟨k, ?_⟩
  convert h using 1 <;> funext x <;> cases x <;> simp [right, left] <;> omega

/-- Eliminate an option using a default output and a computation on its payload. -/
public theorem ComputableInTimeAndSpace.option_elim {f : α → γ} {t s : α → ℕ}
    (hf : ComputableInTimeAndSpace f enc₁ encOut t s) (d : γ) :
    ∃ k, ComputableInTimeAndSpace (fun x => x.elim d f) (encOption enc₁) encOut
      (fun x => 3 * x.elim 0 t + k) (fun x => x.elim 0 s + k) := by
  let get (x : {x : Option α // x.isSome = true}) := x.val.get x.property
  have hs := hf.skipInputPrefix [true] get
    (encIn := (Function.Embedding.subtype (fun x : Option α => x.isSome = true)).trans
      (encOption enc₁)) (by rintro ⟨_ | x, h⟩ <;> first | rfl | contradiction)
  obtain ⟨c, hd⟩ := computableInTimeAndSpace_of_const (encOut := encOut)
    (encIn := (Function.Embedding.subtype (fun x : Option α => x.isSome = false)).trans
      (encOption enc₁)) d
  obtain ⟨k, h⟩ := (computableInTimeAndSpace_option_isSome (enc₁ := enc₁)).dite hs hd
  refine ⟨k + c + 12, ?_⟩
  apply (h.congr_out (f' := fun x => x.elim d f) (encOut' := encOut)
    (by intro x; cases x <;> rfl)).mono <;>
    intro x <;> cases x <;> simp [get, Option.elim] <;> omega

/-- Case analysis on a list. A nonempty list already encodes the pair of its head and tail. -/
public theorem ComputableInTimeAndSpace.list_cases {f : α × List α → γ}
    {t s : α × List α → ℕ}
    (hf : ComputableInTimeAndSpace f (encProd enc₁ (encList enc₁)) encOut t s) (d : γ) :
    ∃ k, ComputableInTimeAndSpace (fun l => List.casesOn l d (Function.curry f))
      (encList enc₁) encOut
      (fun l => List.casesOn l 0 (Function.curry t) + k)
      (fun l => List.casesOn l 0 (Function.curry s) + k) := by
  let pair (x : {l : List α // l.isEmpty = false}) :=
    (x.val.head (List.isEmpty_eq_false_iff.mp x.property), x.val.tail)
  have hp := hf.skipInputPrefix [] pair
    (encIn := (Function.Embedding.subtype (fun l : List α => l.isEmpty = false)).trans
      (encList enc₁)) (by rintro ⟨_ | ⟨a, l⟩, h⟩ <;> first | rfl | contradiction)
  obtain ⟨c, hd⟩ := computableInTimeAndSpace_of_const (encOut := encOut)
    (encIn := (Function.Embedding.subtype (fun l : List α => l.isEmpty = true)).trans
      (encList enc₁)) d
  obtain ⟨k, h⟩ := (computableInTimeAndSpace_list_isEmpty (enc := enc₁)).dite hd hp
  refine ⟨k + c + 10, ?_⟩
  apply (h.congr_out (f' := fun l => List.casesOn l d (Function.curry f)) (encOut' := encOut)
    (by intro l; cases l <;> rfl)).mono <;>
    intro l <;> cases l <;> simp [pair, Function.curry] <;> omega

/-- Eliminate a dependent pair by dispatching on a finite index. Reading the tag takes
constant time. Each bit of its delimited encoding adds a factor of three to the simulation. -/
public theorem ComputableInTimeAndSpace.sigma_elim {ι : Type*} [Finite ι] {δ : ι → Type*}
    {enc : ι ↪ List Bool} {payload : ∀ i, δ i ↪ List Bool}
    {f : ∀ i, δ i → γ} {t s : ∀ i, δ i → ℕ}
    (h : ∀ i, ComputableInTimeAndSpace (f i) (payload i) encOut (t i) (s i)) :
    ∃ k, ComputableInTimeAndSpace (fun p : Sigma δ => f p.1 p.2) (encSigma enc payload) encOut
      (fun p => 3 ^ (Cslib.Encoding.delimit (enc p.1)).length * t p.1 p.2 + k)
      (fun p => s p.1 p.2 + k) := by
  obtain ⟨n, hn⟩ := (Set.finite_range (fun i => (Cslib.Encoding.delimit (enc i)).length)).bddAbove
  have ht : ComputableInTimeAndSpace Sigma.fst (encSigma enc payload) enc (fun _ => n + 1) 0 :=
    (computableInTimeAndSpace_take (encSigma enc payload) n).undelimit fun p => by
      have le : (Cslib.Encoding.delimit (enc p.1)).length ≤ n := hn ⟨p.1, rfl⟩
      simp only [encBits_apply, id_eq, encSigma_apply, List.take_append, List.take_of_length_le le,
        undelimit_delimit_append]
  let get (i : ι) (x : {p : Sigma δ // p.1 = i}) : δ i := x.property ▸ x.val.2
  have branch (i : ι) := (h i).skipInputPrefix (Cslib.Encoding.delimit (enc i)) (get i)
    (encIn := (Function.Embedding.subtype (fun p : Sigma δ => p.1 = i)).trans
      (encSigma enc payload)) (by rintro ⟨⟨j, a⟩, rfl⟩; rfl)
  obtain ⟨k, hm⟩ := ht.matchOn (f := fun i => f i ∘ get i)
    (tf := fun i x => 3 ^ (Cslib.Encoding.delimit (enc i)).length * t i (get i x))
    (sf := fun i => s i ∘ get i) branch
  refine ⟨k + 2 * (n + 1) + 2, ?_⟩
  apply hm.mono <;> intro p <;> simp [get] <;> omega

end Turing.MultiTapeTM
