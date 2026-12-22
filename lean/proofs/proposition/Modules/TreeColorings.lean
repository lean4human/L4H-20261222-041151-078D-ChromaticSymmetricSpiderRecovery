import Mathlib

open SimpleGraph

namespace SpiderColorings

abbrev Proper (G : SimpleGraph V) (C : Type) :=
  {f : V → C // ∀ v w, G.Adj v w → f v ≠ f w}

noncomputable def leafColorings {V C : Type} (G : SimpleGraph V) (v u : V)
    (hv : G.Adj v u) (unique : ∀ w, G.Adj v w → w = u) :
    Proper G C ≃
      (Σ f : Proper (G.induce ({v}ᶜ : Set V)) C, {c : C // c ≠ f.val ⟨u, hv.ne.symm⟩}) := by
  classical
  let restrictColor (f : Proper G C) : Proper (G.induce ({v}ᶜ : Set V)) C :=
    ⟨fun w => f.val w.val, fun x y h => f.property x.val y.val h⟩
  let extendColor (f : Proper (G.induce ({v}ᶜ : Set V)) C) (c : C) (w : V) :=
    if h : w = v then c else f.val ⟨w, h⟩
  have extendProper (f : Proper (G.induce ({v}ᶜ : Set V)) C) (c : C)
      (hc : c ≠ f.val ⟨u, hv.ne.symm⟩) :
      ∀ x y, G.Adj x y → extendColor f c x ≠ extendColor f c y := by
    intro x y hxy
    by_cases hx : x = v
    · subst x
      have hu := unique y hxy
      subst y
      simpa [extendColor, hv.ne.symm] using hc
    by_cases hy : y = v
    · subst y
      have hu := unique x hxy.symm
      subst x
      simpa [extendColor, hv.ne.symm] using hc.symm
    simpa [extendColor, hx, hy] using f.property ⟨x, hx⟩ ⟨y, hy⟩ hxy
  have fiberHEq {f g : Proper (G.induce ({v}ᶜ : Set V)) C} (h : f = g)
      (a : {c : C // c ≠ f.val ⟨u, hv.ne.symm⟩})
      (b : {c : C // c ≠ g.val ⟨u, hv.ne.symm⟩}) (hval : a.val = b.val) : HEq a b := by
    subst g
    exact heq_of_eq (Subtype.ext hval)
  refine ⟨fun f => ⟨restrictColor f, f.val v, f.property v u hv⟩,
    fun p => ⟨extendColor p.1 p.2.val, extendProper p.1 p.2.val p.2.property⟩, ?_, ?_⟩
  · intro f
    apply Subtype.ext
    funext w
    by_cases hw : w = v
    · simp [extendColor, hw]
    · simp [extendColor, restrictColor, hw]
  · rintro ⟨f, c⟩
    have same : restrictColor ⟨extendColor f c.val, extendProper f c.val c.property⟩ = f := by
      apply Subtype.ext
      funext w
      have hw : w.val ≠ v := w.property
      simp [extendColor, restrictColor, hw]
    apply Sigma.ext same
    apply fiberHEq same
    simp [extendColor]

theorem card_ne_point {C : Type} [Fintype C] (c : C) :
    Nat.card {d : C // d ≠ c} = Fintype.card C - 1 := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl (· = c), Fintype.card_subtype_eq]

theorem card_tree_colorings {V : Type} [Finite V] (G : SimpleGraph V) (tree : G.IsTree) (k : ℕ) :
    Nat.card (Proper G (Fin k)) = k * (k - 1) ^ (Nat.card V - 1) := by
  suffices go : ∀ (size : ℕ) (W : Type) [Finite W] (H : SimpleGraph W),
      Nat.card W = size → H.IsTree →
      Nat.card (Proper H (Fin k)) = k * (k - 1) ^ (Nat.card W - 1) from
    go (Nat.card V) V G rfl tree
  intro size
  induction size using Nat.strong_induction_on with
  | h size ih =>
    intro V hV G hsize tree
    classical
    let _ := Fintype.ofFinite V
    by_cases hsmall : Nat.card V ≤ 1
    · have hcard : Fintype.card V = 1 := by
        rw [Nat.card_eq_fintype_card] at hsmall
        have hpos := Fintype.card_pos_iff.mpr tree.connected.nonempty
        omega
      have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp hcard.le
      let e : Proper G (Fin k) ≃ (V → Fin k) :=
        ⟨Subtype.val, fun f => ⟨f, fun x y h => (h.ne (Subsingleton.elim x y)).elim⟩,
          fun _ => rfl, fun _ => rfl⟩
      rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fun, Nat.card_eq_fintype_card]
      simp [hcard]
    · have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by
        simpa only [Nat.card_eq_fintype_card] using Nat.lt_of_not_ge hsmall)
      obtain ⟨v, hv⟩ := tree.exists_vert_degree_one_of_nontrivial
      obtain ⟨u, edge, unique⟩ := degree_eq_one_iff_existsUnique_adj.mp hv
      let s : Set V := {v}ᶜ
      have hTree : (G.induce s).IsTree :=
        ⟨tree.connected.induce_compl_singleton_of_degree_eq_one hv, tree.isAcyclic.induce s⟩
      have size : Nat.card s = Nat.card V - 1 := by
        have eqv : s ≃ {w : V // w ≠ v} := Equiv.refl _
        rw [Nat.card_congr eqv, card_ne_point, Nat.card_eq_fintype_card]
      have lt : Nat.card s < Nat.card V := by omega
      have smaller := ih (Nat.card s) (lt.trans_eq hsize) s (G.induce s) rfl hTree
      rw [Nat.card_congr (leafColorings G v u edge unique), Nat.card_sigma]
      simp only [card_ne_point, Fintype.card_fin, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul]
      rw [← Nat.card_eq_fintype_card]
      rw [smaller, size]
      change (k * (k - 1) ^ (Nat.card V - 1 - 1)) * (k - 1) = _
      rw [mul_assoc, ← pow_succ]
      congr 2
      omega

noncomputable def componentColorings {V C : Type} (G : SimpleGraph V) :
    Proper G C ≃ (∀ j : G.ConnectedComponent, Proper j.toSimpleGraph C) := by
  let vertex (x : V) : G.connectedComponentMk x := ⟨x, rfl⟩
  let restrictColor (f : Proper G C) (j : G.ConnectedComponent) : Proper j.toSimpleGraph C :=
    ⟨fun x => f.val x.val, fun x y h => f.property x.val y.val h⟩
  let joinColor (f : ∀ j : G.ConnectedComponent, Proper j.toSimpleGraph C) (x : V) :=
    (f (G.connectedComponentMk x)).val (vertex x)
  have eval_in_component (f : ∀ j : G.ConnectedComponent, Proper j.toSimpleGraph C)
      (j : G.ConnectedComponent) (x : j) : joinColor f x.val = (f j).val x := by
    revert x
    intro y
    have hy : G.connectedComponentMk y.val = j := y.property
    obtain ⟨w, hw⟩ := y
    dsimp only at hy ⊢
    subst j
    rfl
  refine ⟨restrictColor, fun f => ⟨joinColor f, ?_⟩, ?_, ?_⟩
  · intro x y h
    let j := G.connectedComponentMk x
    let xx : j := vertex x
    let yy : j := ⟨y, j.mem_supp_of_adj_mem_supp xx.property h⟩
    exact (eval_in_component f j xx).trans_ne ((f j).property xx yy h) |>.trans_eq
      (eval_in_component f j yy).symm
  · intro f
    rfl
  · intro f
    funext j
    apply Subtype.ext
    funext x
    exact eval_in_component f j x

theorem card_forest_colorings {V : Type} [Finite V] (G : SimpleGraph V)
    (h : G.IsAcyclic) (k : ℕ) :
    Nat.card (Proper G (Fin k)) =
      k ^ Nat.card G.ConnectedComponent * (k - 1) ^ (Nat.card V - Nat.card G.ConnectedComponent) := by
  classical
  let _ := Fintype.ofFinite G.ConnectedComponent
  have hcards : (∑ j : G.ConnectedComponent, Nat.card j) = Nat.card V := by
    let e : (Σ j : G.ConnectedComponent, ↥j) ≃ V :=
      ⟨fun x => x.2.val, fun x => ⟨G.connectedComponentMk x, x, rfl⟩,
        by
          rintro ⟨j, x, hx⟩
          have hEq : G.connectedComponentMk x = j := hx
          subst j
          rfl,
        fun _ => rfl⟩
    rw [← Nat.card_sigma, Nat.card_congr e]
  have hsum : (∑ j : G.ConnectedComponent, (Nat.card j - 1)) =
      Nat.card V - Nat.card G.ConnectedComponent := by
    have hpoint (j : G.ConnectedComponent) : Nat.card j - 1 + 1 = Nat.card j := by
      have _ : Nonempty (↥j) := ⟨⟨j.nonempty_supp.some, j.nonempty_supp.some_mem⟩⟩
      exact Nat.sub_add_cancel Nat.card_pos
    have htot : (∑ j : G.ConnectedComponent, (Nat.card j - 1 + 1)) = Nat.card V := by
      simp_rw [hpoint]
      exact hcards
    rw [Finset.sum_add_distrib] at htot
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.mul_one,
      ← Nat.card_eq_fintype_card] at htot
    change (∑ j : G.ConnectedComponent, (Nat.card j - 1)) + Nat.card G.ConnectedComponent =
      Nat.card V at htot
    omega
  rw [Nat.card_congr (componentColorings G), Nat.card_pi]
  simp_rw [fun j => card_tree_colorings j.toSimpleGraph (h.isTree_connectedComponent j) k]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_pow_eq_pow_sum, hsum,
    Finset.card_univ, ← Nat.card_eq_fintype_card]

end SpiderColorings
