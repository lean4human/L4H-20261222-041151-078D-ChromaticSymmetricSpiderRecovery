import Mathlib
import InducedConnected
import DegreeMoments
import LeafCounts

open SimpleGraph SpiderRecovery

namespace SpiderPartitions

theorem tree_three_center {V : Type} [Fintype V] (G : SimpleGraph V) (tree : G.IsTree)
    (size : Fintype.card V = 3) :
    ∃! v : V, ∀ w : V, w ≠ v → G.Adj v w := by
  classical
  have _ : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have ed := tree.card_edgeFinset
  have deg := G.sum_degrees_eq_twice_card_edges
  let e : Fin 3 ≃ V := (Fintype.equivFinOfCardEq size).symm
  have pos (v : V) : 0 < G.degree v :=
    (tree.preconnected.minDegree_pos_of_nontrivial).trans_le (G.minDegree_le_degree v)
  have lt (v : V) : G.degree v < 3 := size ▸ G.degree_lt_card_verts v
  have sum : (∑ i : Fin 3, G.degree (e i)) = 4 := by
    have reindex := e.sum_comp (fun v => G.degree v)
    exact reindex.trans (by omega)
  rw [Fin.sum_univ_three] at sum
  have d0 := pos (e 0)
  have d1 := pos (e 1)
  have d2 := pos (e 2)
  have l0 := lt (e 0)
  have l1 := lt (e 1)
  have l2 := lt (e 2)
  have uniqueDegree : ∃! v, G.degree v = 2 := by
    have one : G.degree (e 0) = 2 ∨ G.degree (e 1) = 2 ∨ G.degree (e 2) = 2 := by omega
    have all (i : Fin 3) (hi : G.degree (e i) = 2) : ∀ j, G.degree (e j) = 2 → j = i := by
      intro j hj
      fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; simp at hi hj; omega)
    obtain ⟨i, hi⟩ : ∃ i : Fin 3, G.degree (e i) = 2 := by
      rcases one with h | h | h
      · exact ⟨0,h⟩
      · exact ⟨1,h⟩
      · exact ⟨2,h⟩
    refine ⟨e i,hi, ?_⟩
    intro v hv
    obtain ⟨j,rfl⟩ := e.surjective v
    rw [all i hi j hv]
  have degree_iff (v : V) : G.degree v = 2 ↔ ∀ w : V, w ≠ v → G.Adj v w := by
    rw [show (2 : ℕ) = Fintype.card V - 1 by omega, G.degree_eq_card_sub_one]
    exact ⟨fun h w hne => h hne.symm, fun h _ hne => h _ hne.symm⟩
  obtain ⟨v,hv,only⟩ := uniqueDegree
  exact ⟨v,(degree_iff v).mp hv,fun w hw => only w ((degree_iff w).mpr hw)⟩

abbrev ConnectedTriple {V : Type} (G : SimpleGraph V) :=
  {s : CutSide V 3 // (G.induce s.val).Connected}

theorem connected_triple_center {V : Type} [Finite V] {G : SimpleGraph V}
    (hG : G.IsAcyclic) (s : ConnectedTriple G) :
    ∃! c : s.val.val, ∀ w : s.val.val, w ≠ c → G.Adj c.val w.val := by
  let _ := Fintype.ofFinite (↥s.val.val)
  exact tree_three_center (G.induce s.val.val) ⟨s.property, hG.induce s.val.val⟩
    (Nat.card_eq_fintype_card.symm.trans s.val.property)

noncomputable def tripleCenter {V : Type} [Finite V] {G : SimpleGraph V} (hG : G.IsAcyclic)
    (s : ConnectedTriple G) : s.val.val :=
  (connected_triple_center hG s).exists.choose

theorem tripleCenter_adj {V : Type} [Finite V] {G : SimpleGraph V}
    (hG : G.IsAcyclic) (s : ConnectedTriple G) {x : s.val.val} (hx : x ≠ tripleCenter hG s) :
    G.Adj (tripleCenter hG s).val x.val :=
  (connected_triple_center hG s).exists.choose_spec x hx

theorem tripleCenter_unique {V : Type} [Finite V] {G : SimpleGraph V}
    (hG : G.IsAcyclic) (s : ConnectedTriple G) (x : s.val.val)
    (hx : ∀ y : s.val.val, y ≠ x → G.Adj x.val y.val) :
    tripleCenter hG s = x :=
  (connected_triple_center hG s).unique (fun _ hy => tripleCenter_adj hG s hy) hx

abbrev Wedge {V : Type} (G : SimpleGraph V) :=
  {p : V × V × V // G.Adj p.1 p.2.1 ∧ G.Adj p.1 p.2.2 ∧ p.2.1 ≠ p.2.2}

theorem card_three_vertices {V : Type} [Finite V] {a b c : V}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    Nat.card (↥({a,b,c} : Set V)) = 3 := by
  change ({a,b,c} : Set V).ncard = 3
  rw [Set.ncard_insert_of_notMem (by simp [hab,hac]), Set.ncard_pair hbc]

noncomputable def tripleOfWedge {V : Type} [Finite V] {G : SimpleGraph V}
    (p : Wedge G) : ConnectedTriple G := by
  rcases p with ⟨⟨c,x,y⟩,hx,hy,hxy⟩
  let s : Set V := {c,x,y}
  let root : s := ⟨c, by simp [s]⟩
  have reach (v : s) : (G.induce s).Reachable root v := by
    rcases v with ⟨w,hw⟩
    simp only [s, Set.mem_insert_iff, Set.mem_singleton_iff] at hw
    rcases hw with rfl | rfl | rfl
    · exact Reachable.refl _
    · exact Adj.reachable (G := G.induce s) hx
    · exact Adj.reachable (G := G.induce s) hy
  have _ : Nonempty s := ⟨root⟩
  exact ⟨⟨s,card_three_vertices hx.ne hy.ne hxy⟩, ⟨fun a b => (reach a).symm.trans (reach b)⟩⟩

theorem tripleOfWedge_center {V : Type} [Finite V] {G : SimpleGraph V} (hG : G.IsAcyclic)
    (p : Wedge G) : (tripleCenter hG (tripleOfWedge p)).val = p.val.1 := by
  rcases p with ⟨⟨c,x,y⟩,hx,hy,hxy⟩
  let root : (tripleOfWedge (G := G) ⟨(c,x,y),hx,hy,hxy⟩).val.val := ⟨c, by
    change c ∈ ({c,x,y} : Set V)
    simp⟩
  apply congrArg Subtype.val (tripleCenter_unique hG _ root ?_)
  intro v hv
  have hv' : v.val ≠ c := fun h => hv (Subtype.ext h)
  have hm : v.val ∈ ({c,x,y} : Set V) := v.property
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm
  rcases hm.resolve_left hv' with he | he
  · exact he.symm ▸ hx
  · exact he.symm ▸ hy

abbrev OrderedTriple {V : Type} [Finite V] {G : SimpleGraph V} (hG : G.IsAcyclic) :=
  {p : ConnectedTriple G × V × V // p.2.1 ∈ p.1.val.val ∧ p.2.2 ∈ p.1.val.val ∧
    p.2.1 ≠ (tripleCenter hG p.1).val ∧ p.2.2 ≠ (tripleCenter hG p.1).val ∧ p.2.1 ≠ p.2.2}

noncomputable def wedge_equiv_ordered_triple {V : Type} [Finite V] {G : SimpleGraph V} (hG : G.IsAcyclic) :
    Wedge G ≃ OrderedTriple hG := by
  let toTriple (p : Wedge G) : OrderedTriple hG :=
    ⟨(tripleOfWedge p,p.val.2.1,p.val.2.2), by
      rcases p with ⟨⟨c,x,y⟩,hx,hy,hxy⟩
      change x ∈ ({c,x,y} : Set V) ∧ y ∈ ({c,x,y} : Set V) ∧ _ ∧ _ ∧ _
      simp only [tripleOfWedge_center, Set.mem_insert_iff, Set.mem_singleton_iff, true_or, or_true, true_and]
      exact ⟨hx.ne.symm,hy.ne.symm,hxy⟩⟩
  let fromTriple (p : OrderedTriple hG) : Wedge G :=
    ⟨((tripleCenter hG p.val.1).val,p.val.2.1,p.val.2.2),
      tripleCenter_adj hG p.val.1 (x := ⟨p.val.2.1,p.property.1⟩)
        (fun he => p.property.2.2.1 (congrArg Subtype.val he)),
      tripleCenter_adj hG p.val.1 (x := ⟨p.val.2.2,p.property.2.1⟩)
        (fun he => p.property.2.2.2.1 (congrArg Subtype.val he)),
      p.property.2.2.2.2⟩
  refine ⟨toTriple,fromTriple,?_,?_⟩
  · intro p
    apply Subtype.ext
    exact Prod.ext (tripleOfWedge_center hG p) rfl
  · intro p
    apply Subtype.ext
    refine Prod.ext ?_ rfl
    apply Subtype.ext
    apply Subtype.ext
    let c : V := (tripleCenter hG p.val.1).val
    let x := p.val.2.1
    let y := p.val.2.2
    change ({c,x,y} : Set V) = p.val.1.val.val
    have hsub : ({c,x,y} : Set V) ⊆ p.val.1.val.val :=
      Set.insert_subset (tripleCenter hG p.val.1).property
        (Set.insert_subset p.property.1 (Set.singleton_subset_iff.mpr p.property.2.1))
    apply Set.eq_of_subset_of_ncard_le hsub
    exact le_of_eq (p.val.1.val.property.trans
      (card_three_vertices (Ne.symm p.property.2.2.1) (Ne.symm p.property.2.2.2.1) p.property.2.2.2.2).symm)

theorem card_distinct_pair {W : Type} [Finite W] :
    Nat.card {p : W × W // p.1 ≠ p.2} = Nat.card W * (Nat.card W - 1) := by
  classical
  let _ := Fintype.ofFinite W
  let e : {p : W × W // p.1 ≠ p.2} ≃ (Σ x : W, {y : W // y ≠ x}) :=
    ⟨fun p => ⟨p.val.1,p.val.2,p.property.symm⟩,
      fun p => ⟨(p.1,p.2.val),p.2.property.symm⟩, fun _ => rfl, fun _ => rfl⟩
  rw [Nat.card_congr e, Nat.card_sigma]
  simp only [SpiderColorings.card_ne_point, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  simp

theorem card_wedge {V : Type} [Fintype V] (G : SimpleGraph V) :
    Nat.card (Wedge G) = ∑ v, Nat.card (G.neighborSet v) * (Nat.card (G.neighborSet v) - 1) := by
  let e : Wedge G ≃ (Σ v : V, {p : ↥(G.neighborSet v) × ↥(G.neighborSet v) // p.1 ≠ p.2}) :=
    ⟨fun p => ⟨p.val.1, (⟨p.val.2.1,p.property.1⟩,⟨p.val.2.2,p.property.2.1⟩),
        fun h => p.property.2.2 (congrArg Subtype.val h)⟩,
      fun p => ⟨(p.1,p.2.val.1.val,p.2.val.2.val),p.2.val.1.property,p.2.val.2.property,
        fun h => p.2.property (Subtype.ext h)⟩,
      fun _ => rfl, fun _ => rfl⟩
  rw [Nat.card_congr e, Nat.card_sigma]
  exact Finset.sum_congr rfl (fun _ _ => card_distinct_pair)

theorem card_ordered_triple {V : Type} [Finite V] {G : SimpleGraph V} (hG : G.IsAcyclic) :
    Nat.card (OrderedTriple hG) = 2 * Nat.card (ConnectedTriple G) := by
  classical
  let _ := Fintype.ofFinite (ConnectedTriple G)
  let R (s : ConnectedTriple G) := {v : s.val.val // v ≠ tripleCenter hG s}
  let e : OrderedTriple hG ≃ (Σ s : ConnectedTriple G, {p : R s × R s // p.1 ≠ p.2}) :=
    ⟨fun p => ⟨p.val.1,
        (⟨⟨p.val.2.1,p.property.1⟩, fun he => p.property.2.2.1 (congrArg Subtype.val he)⟩,
         ⟨⟨p.val.2.2,p.property.2.1⟩, fun he => p.property.2.2.2.1 (congrArg Subtype.val he)⟩),
        fun he => p.property.2.2.2.2 (congrArg (fun z => z.val.val) he)⟩,
      fun p => ⟨(p.1,p.2.val.1.val.val,p.2.val.2.val.val),p.2.val.1.val.property,p.2.val.2.val.property,
        fun he => p.2.val.1.property (Subtype.ext he),
        fun he => p.2.val.2.property (Subtype.ext he),
        fun he => p.2.property (Subtype.ext (Subtype.ext he))⟩,
      fun _ => rfl, fun _ => rfl⟩
  have size (s : ConnectedTriple G) : Nat.card (R s) = 2 := by
    let _ := Fintype.ofFinite (↥s.val.val)
    have hsize : Fintype.card (↥s.val.val) = 3 := Nat.card_eq_fintype_card.symm.trans s.val.property
    unfold R
    rw [SpiderColorings.card_ne_point, hsize]
  rw [Nat.card_congr e, Nat.card_sigma]
  simp_rw [card_distinct_pair, size]
  norm_num [Nat.card_eq_fintype_card, Nat.mul_comm]

theorem degree_square_sum {V : Type} [Fintype V] (G : SimpleGraph V) (hG : G.IsAcyclic) :
    (∑ v, Nat.card (G.neighborSet v) ^ 2) =
      (∑ v, Nat.card (G.neighborSet v)) + 2 * Nat.card (ConnectedTriple G) := by
  have count := Nat.card_congr (wedge_equiv_ordered_triple hG)
  rw [card_wedge, card_ordered_triple] at count
  rw [← count, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro v _
  set d := Nat.card (G.neighborSet v)
  by_cases hz : d = 0
  · simp [hz]
  · have hs : d - 1 + 1 = d := Nat.sub_add_cancel (Nat.pos_of_ne_zero hz)
    nlinarith [congrArg (d * ·) hs]

theorem leaf_markers {V : Type} [Fintype V] (G : SimpleGraph V) :
    (∑ v, leafMarker (Nat.card (G.neighborSet v))) =
      Nat.card {v : V // Nat.card (G.neighborSet v) = 1} := by
  classical
  unfold leafMarker
  rw [Finset.sum_boole, Nat.card_eq_fintype_card, Fintype.card_subtype]
  rfl

theorem tree_degree_sum {V : Type} [Fintype V] (G : SimpleGraph V) (hG : G.IsTree) :
    (∑ v, Nat.card (G.neighborSet v)) = 2 * (Fintype.card V - 1) := by
  classical
  simp_rw [Nat.card_eq_fintype_card, G.card_neighborSet_eq_degree]
  rw [G.sum_degrees_eq_twice_card_edges]
  have he := hG.card_edgeFinset
  omega

theorem same_profiles_force_spider {n m : ℕ} {T : SimpleGraph (Fin n)} {U : SimpleGraph (Fin m)}
    (h : SameProfiles T U) (hT : T.IsTree) (hU : U.IsTree)
    (spider : ∃! v, 3 ≤ Nat.card (T.neighborSet v)) :
    ∃! v, 3 ≤ Nat.card (U.neighborSet v) := by
  classical
  have hn : 3 < n := by
    obtain ⟨v,hv,_⟩ := spider
    simp only [Nat.card_eq_fintype_card, T.card_neighborSet_eq_degree] at hv
    have hl := T.degree_lt_card_verts v
    simp only [Fintype.card_fin] at hl
    omega
  have same := same_order h (by omega)
  subst m
  have _ : Nontrivial (Fin n) := Fintype.one_lt_card_iff_nontrivial.mp (by simpa using (by omega : 1 < n))
  have pos (G : SimpleGraph (Fin n)) (ht : G.IsTree) (v : Fin n) :
      0 < Nat.card (G.neighborSet v) := by
    rw [Nat.card_eq_fintype_card, G.card_neighborSet_eq_degree]
    exact ht.preconnected.minDegree_pos_of_nontrivial.trans_le (G.minDegree_le_degree v)
  have total := (tree_degree_sum T hT).trans (tree_degree_sum U hU).symm
  have leaves := same_leaf_counts h hT hU (by omega)
  have triples := same_induced_connected_counts h hT.isAcyclic hU.isAcyclic 3 (by decide) hn.le
  have squares : (∑ v, Nat.card (T.neighborSet v) ^ 2) =
      (∑ v, Nat.card (U.neighborSet v) ^ 2) := by
    rw [degree_square_sum T hT.isAcyclic, degree_square_sum U hU.isAcyclic, total]
    exact congrArg (fun x => (∑ v, Nat.card (U.neighborSet v)) + 2 * x) triples
  exact spider_degree_criterion (fun v => Nat.card (T.neighborSet v))
    (fun v => Nat.card (U.neighborSet v)) (pos T hT) (pos U hU) rfl total
    ((leaf_markers T).trans (leaves.trans (leaf_markers U).symm)) squares spider

end SpiderPartitions
