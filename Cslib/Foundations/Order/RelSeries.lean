/-
Copyright (c) 2026 Aviv Bar Natan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aviv Bar Natan
-/

module

public import Cslib.Init
public import Mathlib.Order.RelSeries

/-!
# Relation series and reachability in a bounded number of steps

`SetRel.ReachesWithin r a b n` says that `a` reaches `b` in at most `n` steps of `r`: there is a
relation series of `r` from `a` to `b` of length at most `n`. It composes by `refl`, `single`,
`head` and `trans`. It is carried along homomorphisms by `map`, and by `mapRefl` along maps that
may contract steps to points.

Reachability without leaving a set `s` is reachability in the restriction `r ∩ s ×ˢ s` of `r`.
`SetRel.Hom.restrict` and `SetRel.Hom.restrictRefl` restrict homomorphisms, and
`RelSeries.restrict` and `RelSeries.mem_of_inter_prod` convert between series of `r` inside `s` and
series of the restriction.

## Main definitions

* `SetRel.ReachesWithin`: reachability in at most `n` steps.
* `SetRel.Hom.restrict`: a homomorphism that maps `s` into `u`, restricted to `s` and `u`.
* `RelSeries.restrict`: a series inside `s`, as a series of the restriction to `s`.

## Main results

* `RelSeries.exists_of_id_union`: a series of the reflexive closure `SetRel.id ∪ r` contains a
  series of `r` with the same ends.
* `SetRel.ReachesWithin.mapRefl`: reachability is preserved by maps that may contract steps.
-/

@[expose] public section

variable {α β : Type*} {r r₁ : SetRel α α} {r' : SetRel β β} {s : Set α} {u : Set β}

namespace RelSeries

/-- A member of a mapped series is the image of a member. -/
lemma exists_of_mem_map {p : RelSeries r} {f : r.Hom r'} {b : β} (hb : b ∈ p.map f) :
    ∃ a ∈ p, f a = b :=
  let ⟨i, hi⟩ := hb
  ⟨p i, ⟨i, rfl⟩, hi⟩

/-- A member of two joined series lies on one of them. -/
lemma mem_or_mem_of_mem_smash {p q : RelSeries r} {h : p.last = q.head} {a : α}
    (ha : a ∈ p.smash q h) : a ∈ p ∨ a ∈ q := by
  obtain ⟨j, rfl⟩ := ha
  refine Fin.addCases (m := p.length) (n := q.length + 1) (fun j => .inl ⟨j.castSucc, ?_⟩)
    (fun j => .inr ⟨j, ?_⟩) j <;> simp [smash]

/-- **Dropping stutters.** A series of the reflexive closure of `r` contains a series of `r` with
the same ends that is at most as long: the repeated members are dropped. -/
lemma exists_of_id_union (p : RelSeries (SetRel.id ∪ r)) :
    ∃ q : RelSeries r, q.head = p.head ∧ q.last = p.last ∧ q.length ≤ p.length ∧
      ∀ a ∈ q, a ∈ p := by
  have mem_cons {r : SetRel α α} (p : RelSeries r) (x : α) (hx : (x, p.head) ∈ r) (a : α) :
      a ∈ p.cons x hx ↔ a = x ∨ a ∈ p := by
    rw [← mem_toList, toList_cons, List.mem_cons, mem_toList]
  induction p using inductionOn with
  | singleton x => exact ⟨.singleton r x, rfl, rfl, le_rfl, fun a ha => ha⟩
  | cons p x hx ih =>
    obtain ⟨q, hh, hl, hlen, hq⟩ := ih
    rcases (id hx : x = p.head ∨ (x, p.head) ∈ r) with e | hx'
    · refine ⟨q, hh.trans e.symm, by rw [last_cons]; exact hl, by rw [cons_length]; lia,
        fun a ha => ?_⟩
      exact (mem_cons p x _ a).mpr (.inr (hq a ha))
    · refine ⟨q.cons x (hh ▸ hx'), rfl, by rw [last_cons, last_cons]; exact hl,
        by rw [cons_length, cons_length]; lia, fun a ha => ?_⟩
      rcases (mem_cons q x _ a).mp ha with rfl | ha
      · exact (mem_cons p _ _ a).mpr (.inl rfl)
      · exact (mem_cons p x _ a).mpr (.inr (hq a ha))

/-- A series whose members lie in `s`, as a series of the restriction of `r` to `s`. -/
@[simps length toFun]
def restrict (p : RelSeries r) (hp : ∀ a ∈ p, a ∈ s) : RelSeries (r ∩ s ×ˢ s) where
  length := p.length
  toFun := p
  step i := ⟨p.step i, hp _ ⟨_, rfl⟩, hp _ ⟨_, rfl⟩⟩

@[simp] lemma head_restrict (p : RelSeries r) (hp : ∀ a ∈ p, a ∈ s) :
    (p.restrict hp).head = p.head := rfl

@[simp] lemma last_restrict (p : RelSeries r) (hp : ∀ a ∈ p, a ∈ s) :
    (p.restrict hp).last = p.last := rfl

/-- A series of the restriction of `r` to `s` with at least one step lies in `s`. -/
lemma mem_of_inter_prod (p : RelSeries (r ∩ s ×ˢ s)) (hp : p.length ≠ 0) {a : α}
    (ha : a ∈ p) : a ∈ s := by
  obtain ⟨i, rfl⟩ := ha
  rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
  · exact (p.step j).2.1
  · obtain ⟨j, hj⟩ := Nat.exists_eq_add_one_of_ne_zero hp
    have := (p.step ⟨j, by lia⟩).2.2
    simpa [Fin.last, hj] using this

end RelSeries

namespace SetRel

/-- A homomorphism of relations that maps `s` into `u` is a homomorphism of their restrictions. -/
def Hom.restrict (f : r.Hom r') (hf : Set.MapsTo f s u) : (r ∩ s ×ˢ s).Hom (r' ∩ u ×ˢ u) :=
  ⟨f, fun ⟨h, ha, hb⟩ => ⟨f.map_rel h, hf ha, hf hb⟩⟩

@[simp] lemma Hom.restrict_apply (f : r.Hom r') (hf : Set.MapsTo f s u) (a : α) :
    f.restrict hf a = f a := rfl

/-- A map that sends every step of `r` to a step of `r'` or to a point, and `s` into `u`, does so
for the restrictions to `s` and `u`. -/
def Hom.restrictRefl (f : r.Hom (SetRel.id ∪ r')) (hf : Set.MapsTo f s u) :
    (r ∩ s ×ˢ s).Hom (SetRel.id ∪ r' ∩ u ×ˢ u) :=
  ⟨f, fun ⟨h, ha, hb⟩ => (f.map_rel h).imp id fun h => ⟨h, hf ha, hf hb⟩⟩

@[simp] lemma Hom.restrictRefl_apply (f : r.Hom (SetRel.id ∪ r')) (hf : Set.MapsTo f s u)
    (a : α) : f.restrictRefl hf a = f a := rfl

/-- `a` reaches `b` in at most `n` steps of `r`: there is a relation series of `r` from `a` to `b`
of length at most `n`. -/
def ReachesWithin (r : SetRel α α) (a b : α) (n : ℕ) : Prop :=
  ∃ p : RelSeries r, p.head = a ∧ p.last = b ∧ p.length ≤ n

namespace ReachesWithin

variable {a b c : α} {m n : ℕ}

/-- Every element reaches itself in no steps. -/
lemma refl (a : α) : r.ReachesWithin a a 0 :=
  ⟨.singleton r a, rfl, rfl, le_rfl⟩

/-- A step reaches in one step. -/
lemma single (h : a ~[r] b) : r.ReachesWithin a b 1 :=
  ⟨(RelSeries.singleton r a).snoc b (show ((RelSeries.singleton r a).last, b) ∈ r from h),
    by simp, by simp, by simp⟩

/-- Reachability is transitive, the step bounds adding. -/
lemma trans (h : r.ReachesWithin a b m) (h' : r.ReachesWithin b c n) :
    r.ReachesWithin a c (m + n) :=
  let ⟨p, hh, hl, hm⟩ := h
  let ⟨q, hh', hl', hn⟩ := h'
  ⟨p.smash q (hl.trans hh'.symm), by simp [hh], by simp [hl'], by simp; lia⟩

/-- A step followed by reachability. -/
lemma head (h : a ~[r] b) (h' : r.ReachesWithin b c n) : r.ReachesWithin a c (n + 1) :=
  Nat.add_comm 1 n ▸ (single h).trans h'

/-- The step bound can be increased. -/
lemma mono (h : r.ReachesWithin a b m) (hn : m ≤ n) : r.ReachesWithin a b n :=
  let ⟨p, hh, hl, hm⟩ := h
  ⟨p, hh, hl, hm.trans hn⟩

/-- A homomorphism of relations preserves reachability. -/
lemma map (f : r.Hom r') (h : r.ReachesWithin a b n) : r'.ReachesWithin (f a) (f b) n :=
  let ⟨p, hh, hl, hn⟩ := h
  ⟨p.map f, by simp [hh], by simp [hl], hn⟩

/-- Reachability is monotone in the relation. -/
lemma mono_rel (h : r.ReachesWithin a b n) (hr : r ⊆ r₁) : r₁.ReachesWithin a b n :=
  h.map (r' := r₁) ⟨id, fun h => hr h⟩

/-- **Dropping stutters.** Reachability in the reflexive closure is reachability. -/
lemma of_id_union (h : (SetRel.id ∪ r).ReachesWithin a b n) : r.ReachesWithin a b n :=
  let ⟨p, hh, hl, hn⟩ := h
  let ⟨q, hqh, hql, hqn, _⟩ := p.exists_of_id_union
  ⟨q, hqh.trans hh, hql.trans hl, hqn.trans hn⟩

/-- **A map that may contract steps.** A map that sends every step of `r` to a step of `r'` or to a
single point preserves reachability, in at most as many steps. -/
lemma mapRefl (f : r.Hom (SetRel.id ∪ r')) (h : r.ReachesWithin a b n) :
    r'.ReachesWithin (f a) (f b) n :=
  (h.map f).of_id_union

/-- In the restriction to `s`, the start of a run with at least one step lies in `s`. -/
lemma head_mem_of_ne (h : (r ∩ s ×ˢ s).ReachesWithin a b n) (hab : a ≠ b) : a ∈ s :=
  let ⟨p, hh, hl, _⟩ := h
  hh ▸ p.mem_of_inter_prod (fun h0 => hab (hh ▸ hl ▸
    RelSeries.subsingleton_of_length_eq_zero h0 p.head_mem p.last_mem)) p.head_mem

/-- In the restriction to `s`, the end of a run with at least one step lies in `s`. -/
lemma last_mem_of_ne (h : (r ∩ s ×ˢ s).ReachesWithin a b n) (hab : a ≠ b) : b ∈ s :=
  let ⟨p, hh, hl, _⟩ := h
  hl ▸ p.mem_of_inter_prod (fun h0 => hab (hh ▸ hl ▸
    RelSeries.subsingleton_of_length_eq_zero h0 p.head_mem p.last_mem)) p.last_mem

/-- A run in the restriction to `s` that starts in `s` is a series of `r` through `s`. -/
lemma exists_of_inter_prod (h : (r ∩ s ×ˢ s).ReachesWithin a b n) (ha : a ∈ s) :
    ∃ p : RelSeries r, p.head = a ∧ p.last = b ∧ p.length ≤ n ∧ ∀ x ∈ p, x ∈ s := by
  obtain ⟨q, rfl, rfl, hn⟩ := h
  refine ⟨q.map ⟨id, fun h => h.1⟩, rfl, rfl, hn, fun x hx => ?_⟩
  obtain ⟨x, hx, rfl⟩ := RelSeries.exists_of_mem_map hx
  by_cases h0 : q.length = 0
  · exact RelSeries.subsingleton_of_length_eq_zero h0 q.head_mem hx ▸ ha
  · exact q.mem_of_inter_prod h0 hx

/-- A series of `r` through `s` is a run in the restriction to `s`. -/
lemma of_forall_mem (p : RelSeries r) (hp : ∀ x ∈ p, x ∈ s) :
    (r ∩ s ×ˢ s).ReachesWithin p.head p.last p.length :=
  ⟨p.restrict hp, rfl, rfl, le_rfl⟩

end ReachesWithin

end SetRel
