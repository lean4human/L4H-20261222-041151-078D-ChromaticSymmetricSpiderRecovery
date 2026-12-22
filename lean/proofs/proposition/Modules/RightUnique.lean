import Mathlib
import SplitPalettes

open SimpleGraph SpiderRecovery

namespace SpiderPartitions

def RightUnique {V C D : Type} (f : V → C ⊕ D) :=
  ∀ x y : V, ∀ d : D, f x = Sum.inr d → f y = Sum.inr d → x = y

theorem right_unique_iff {V C D : Type} [Fintype V] (f : V → C ⊕ D) :
    RightUnique f ↔ ∀ d : D, profile f (Sum.inr d) ≤ 1 := by
  classical
  constructor
  · intro h d
    unfold profile
    rw [Nat.card_eq_fintype_card, Fintype.card_le_one_iff_subsingleton]
    exact ⟨fun x y => Subtype.ext (h x.val y.val d x.property y.property)⟩
  · intro h x y d hx hy
    have hd := h d
    unfold profile at hd
    rw [Nat.card_eq_fintype_card, Fintype.card_le_one_iff_subsingleton] at hd
    exact congrArg (fun z : {v : V // f v = Sum.inr d} => z.val) (hd.elim ⟨x,hx⟩ ⟨y,hy⟩)

theorem equal_restricted_palette_counts {n m k l : ℕ} {T : SimpleGraph (Fin n)}
    {U : SimpleGraph (Fin m)} (h : SameProfiles T U) (hk : 0 < k) (a : ℕ) :
    Nat.card {f : Proper T (Fin k ⊕ Fin l) //
      Nat.card (leftSide f) = a ∧ RightUnique f.val} =
    Nat.card {f : Proper U (Fin k ⊕ Fin l) //
      Nat.card (leftSide f) = a ∧ RightUnique f.val} := by
  let select (c : Fin (k + l)) : Prop := (finSumFinEquiv.symm c : Fin k ⊕ Fin l).isLeft
  let P (d : Fin (k + l) → ℕ) :=
    (∑ i : Subtype select, d i.val) = a ∧ ∀ j : Fin l, d (Fin.natAdd k j) ≤ 1
  have count {b : ℕ} (G : SimpleGraph (Fin b)) :
      Nat.card {f : Proper G (Fin k ⊕ Fin l) //
        Nat.card (leftSide f) = a ∧ RightUnique f.val} =
      Nat.card {f : Proper G (Fin (k + l)) // P (profile f.val)} := by
    let renumber : Proper G (Fin k ⊕ Fin l) ≃ Proper G (Fin (k + l)) :=
      Equiv.subtypeEquiv (Equiv.arrowCongr (Equiv.refl _) finSumFinEquiv) (by
        intro f
        change (∀ v w, G.Adj v w → f v ≠ f w) ↔
          (∀ v w, G.Adj v w → finSumFinEquiv (f v) ≠ finSumFinEquiv (f w))
        simp only [ne_eq, Equiv.apply_eq_iff_eq])
    apply Nat.card_congr
    apply Equiv.subtypeEquiv renumber
    intro f
    have he : Nat.card (leftSide f) = ∑ i : Subtype select, profile (renumber f).val i.val := by
      refine (Nat.card_congr ?_).trans (palette_size (renumber f).val select)
      apply Equiv.subtypeEquivRight
      intro v
      change (f.val v).isLeft = true ↔
        (finSumFinEquiv.symm (finSumFinEquiv (f.val v))).isLeft = true
      rw [Equiv.symm_apply_apply]
    have hright (d : Fin l) : profile f.val (Sum.inr d) = profile (renumber f).val (Fin.natAdd k d) := by
      apply Nat.card_congr
      apply Equiv.subtypeEquivRight
      intro v
      rw [← finSumFinEquiv_apply_right]
      change _ ↔ finSumFinEquiv (f.val v) = finSumFinEquiv (Sum.inr d)
      exact finSumFinEquiv.apply_eq_iff_eq.symm
    change _ ∧ _ ↔ (∑ i : Subtype select, profile (renumber f).val i.val) = a ∧ _
    rw [he, right_unique_iff]
    simp_rw [hright]
  rw [count T, count U]
  exact profile_predicate_card h (by omega) P (max n m) (le_max_left _ _) (le_max_right _ _)

noncomputable def right_embedding_split {V C D : Type} (G : SimpleGraph V) (s : Set V) :
    {f : Proper G (C ⊕ D) // leftSide f = s ∧ RightUnique f.val} ≃
      Proper (G.induce s) C × (↥sᶜ ↪ D) := by
  classical
  let e := paletteSplit (C := C) (D := D) G s
  let classify : {f : Proper G (C ⊕ D) // leftSide f = s ∧ RightUnique f.val} ≃
      {f : {f : Proper G (C ⊕ D) // leftSide f = s} // RightUnique f.val.val} :=
    ⟨fun f => ⟨⟨f.val,f.property.1⟩,f.property.2⟩,
      fun f => ⟨f.val.val,f.val.property,f.property⟩, fun _ => rfl, fun _ => rfl⟩
  have hn (p : Proper (G.induce s) C × Proper (G.induce sᶜ) D) :
      Function.Injective p.2.val ↔ RightUnique (e.symm p).val.val := by
    let f (v : V) : C ⊕ D :=
      if h : v ∈ s then Sum.inl (p.1.val ⟨v,h⟩) else Sum.inr (p.2.val ⟨v,h⟩)
    change Function.Injective p.2.val ↔ RightUnique f
    constructor
    · intro inj x y d hx hy
      have nx : x ∉ s := by
        intro h
        simp [f, h] at hx
      have ny : y ∉ s := by
        intro h
        simp [f, h] at hy
      have ex : p.2.val ⟨x,nx⟩ = d := by simpa [f,nx] using hx
      have ey : p.2.val ⟨y,ny⟩ = d := by simpa [f,ny] using hy
      exact congrArg Subtype.val (inj (ex.trans ey.symm))
    · intro h x y eq
      have hx : x.val ∉ s := x.property
      have hy : y.val ∉ s := y.property
      exact Subtype.ext (h x.val y.val (p.2.val y)
        (by simp [f,hx,eq]) (by simp [f,hy]))
  let reindex : {p : Proper (G.induce s) C × Proper (G.induce sᶜ) D //
      Function.Injective p.2.val} ≃
      {f : {f : Proper G (C ⊕ D) // leftSide f = s} // RightUnique f.val.val} :=
    Equiv.subtypeEquiv e.symm hn
  let pack : {p : Proper (G.induce s) C × Proper (G.induce sᶜ) D //
      Function.Injective p.2.val} ≃ Proper (G.induce s) C × (↥sᶜ ↪ D) :=
    ⟨fun p => (p.val.1, ⟨p.val.2.val,p.property⟩),
      fun p => ⟨(p.1,⟨p.2,fun x y h eq => h.ne (p.2.injective eq)⟩), p.2.injective⟩,
      fun _ => rfl, fun _ => rfl⟩
  exact classify.trans (reindex.symm.trans pack)

theorem count_restricted_palettes {V : Type} [Finite V] (G : SimpleGraph V) (k l a : ℕ) :
    Nat.card {f : Proper G (Fin k ⊕ Fin l) // Nat.card (leftSide f) = a ∧ RightUnique f.val} =
      ∑ s ∈ @Finset.univ _ (Fintype.ofFinite {s : Set V // Nat.card s = a}),
        Nat.card (Proper (G.induce s.val) (Fin k)) * Nat.card (↥s.valᶜ ↪ Fin l) := by
  classical
  let _ := Fintype.ofFinite {s : Set V // Nat.card s = a}
  let F := {f : Proper G (Fin k ⊕ Fin l) // RightUnique f.val}
  let classify :
      {f : Proper G (Fin k ⊕ Fin l) // Nat.card (leftSide f) = a ∧ RightUnique f.val} ≃
        {f : F // Nat.card (leftSide f.val) = a} :=
    ⟨fun f => ⟨⟨f.val,f.property.2⟩,f.property.1⟩,
      fun f => ⟨f.val.val,f.property,f.val.property⟩, fun _ => rfl, fun _ => rfl⟩
  rw [Nat.card_congr classify, ← Nat.card_congr (Equiv.sigmaSubtypeFiberEquivSubtype
    (fun f : F => leftSide f.val) (q := fun s : Set V => Nat.card s = a) (fun _ => Iff.rfl)),
    Nat.card_sigma]
  apply Finset.sum_congr rfl
  intro s _
  let eqv : {f : F // leftSide f.val = s.val} ≃
      {f : Proper G (Fin k ⊕ Fin l) // leftSide f = s.val ∧ RightUnique f.val} :=
    ⟨fun f => ⟨f.val.val,f.property,f.val.property⟩,
      fun f => ⟨⟨f.val,f.property.2⟩,f.property.1⟩, fun _ => rfl, fun _ => rfl⟩
  rw [Nat.card_congr eqv, Nat.card_congr (right_embedding_split G s.val), Nat.card_prod]

end SpiderPartitions
