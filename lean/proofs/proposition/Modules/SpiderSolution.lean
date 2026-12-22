import Mathlib
import LegCutSizes

open SimpleGraph SpiderPartitions

namespace SpiderRecovery

theorem LegTips.adj_iff_incident {V : Type} [Fintype V] {G : SimpleGraph V} {tree : G.IsTree} {r : V}
    (tips : LegTips tree r) (nonbranch : ∀ v, v ≠ r → Nat.card (G.neighborSet v) < 3)
    (x y : V) :
    G.Adj x y ↔ ∃ z : LegSlot tips,
      (x = tips.parent z ∧ y = tips.child z) ∨ (y = tips.parent z ∧ x = tips.child z) := by
  constructor
  · intro e
    have hd := tree.dist_eq_dist_add_one_of_adj r e
    rw [← rootWalk_length_eq_dist tree r x, ← rootWalk_length_eq_dist tree r y] at hd
    rcases hd with h | h
    · obtain ⟨z,hz⟩ := (tips.outwardEquiv nonbranch).surjective ⟨(y,x),e.symm,by dsimp; omega⟩
      have eq : (tips.parent z,tips.child z) = (y,x) := congrArg Subtype.val hz
      exact ⟨z,.inr ⟨(congrArg Prod.fst eq).symm,(congrArg Prod.snd eq).symm⟩⟩
    · obtain ⟨z,hz⟩ := (tips.outwardEquiv nonbranch).surjective ⟨(x,y),e,by dsimp; omega⟩
      have eq : (tips.parent z,tips.child z) = (x,y) := congrArg Subtype.val hz
      exact ⟨z,.inl ⟨(congrArg Prod.fst eq).symm,(congrArg Prod.snd eq).symm⟩⟩
  · rintro ⟨z,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩
    · exact tips.parent_adj_child z
    · exact (tips.parent_adj_child z).symm

noncomputable def legIso {V W : Type} [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    {treeG : G.IsTree} {treeH : H.IsTree} {r : V} {s : W}
    (Gtips : LegTips treeG r) (Htips : LegTips treeH s)
    (noG : ∀ v, v ≠ r → Nat.card (G.neighborSet v) < 3)
    (noH : ∀ w, w ≠ s → Nat.card (H.neighborSet w) < 3)
    (matchLegs : G.neighborSet r ≃ H.neighborSet s)
    (same : ∀ i, Htips.length (matchLegs i) = Gtips.length i) : G ≃g H := by
  let g := Gtips.vertexEquiv noG
  let h := Htips.vertexEquiv noH
  let e : LegSlot Gtips ≃ LegSlot Htips :=
    Equiv.sigmaCongr matchLegs (fun i => finCongr (same i).symm)
  let f := g.symm.trans ((Equiv.optionCongr e).trans h)
  have lift (z : LegCoords Gtips) : f (Gtips.vertex z) = Htips.vertex ((Equiv.optionCongr e) z) := by
    change f (g z) = h ((Equiv.optionCongr e) z)
    simp [f]
  have child (z : LegSlot Gtips) : f (Gtips.child z) = Htips.child (e z) := lift (some z)
  have depth (z : LegSlot Gtips) : (e z).2.val = z.2.val := rfl
  have parent (z : LegSlot Gtips) : f (Gtips.parent z) = Htips.parent (e z) := by
    by_cases h0 : z.2.val = 0
    · have hrG : Gtips.parent z = Gtips.vertex none := by simp [LegTips.parent,LegTips.vertex,h0]
      have hrH : Htips.parent (e z) = Htips.vertex none := by simp [LegTips.parent,LegTips.vertex,depth,h0]
      rw [hrG, hrH, lift]
      rfl
    · let p : Fin (Gtips.length z.1) := ⟨z.2.val - 1, by have := z.2.isLt; omega⟩
      have hpG : Gtips.parent z = Gtips.child ⟨z.1,p⟩ := by
        unfold LegTips.parent LegTips.child LegTips.vertex
        dsimp [p]
        rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero h0)]
      rw [hpG, child]
      change (rootWalk treeH s (Htips.tip (e ⟨z.1,p⟩).1)).getVert ((e ⟨z.1,p⟩).2.val+1) =
        (rootWalk treeH s (Htips.tip (e z).1)).getVert (e z).2.val
      have sameFirst : (e ⟨z.1,p⟩).1 = (e z).1 := rfl
      simp only [depth]
      rw [sameFirst]
      dsimp [p]
      rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero h0)]
  refine ⟨f, ?_⟩
  intro x y
  rw [Htips.adj_iff_incident noH, Gtips.adj_iff_incident noG]
  constructor
  · rintro ⟨w,hw⟩
    obtain ⟨z,rfl⟩ := e.surjective w
    rw [← parent, ← child] at hw
    refine ⟨z,?_⟩
    simpa only [Equiv.apply_eq_iff_eq] using hw
  · rintro ⟨z,hz⟩
    refine ⟨e z,?_⟩
    rw [← parent, ← child]
    simpa only [Equiv.apply_eq_iff_eq] using hz

theorem exact_spider_recovery {n m : ℕ} {T : SimpleGraph (Fin n)} {U : SimpleGraph (Fin m)}
    (Ttree : T.IsTree) (Utree : U.IsTree) (spider : ∃! v, 3 ≤ Nat.card (T.neighborSet v))
    (profiles : SameProfiles T U) : Nonempty (T ≃g U) := by
  classical
  have other := same_profiles_force_spider profiles Ttree Utree spider
  obtain ⟨r,hr,onlyR⟩ := spider
  obtain ⟨s,hs,onlyS⟩ := other
  have noG (v : Fin n) (hv : v ≠ r) : Nat.card (T.neighborSet v) < 3 :=
    Nat.lt_of_not_ge (fun h => hv (onlyR v h))
  have noH (v : Fin m) (hv : v ≠ s) : Nat.card (U.neighborSet v) < 3 :=
    Nat.lt_of_not_ge (fun h => hv (onlyS v h))
  let Gtips := selectLegTips Ttree r
  let Htips := selectLegTips Utree s
  have positive : 0 < n := Nat.pos_of_ne_zero (fun hn => Fin.elim0 (hn ▸ r))
  have size := same_order profiles positive
  subst m
  have hN : Nat.card (Fin n) = n := Nat.card_fin n
  have Gsum : 1 + ∑ i, Gtips.length i = n := by
    simpa only [Fintype.card_fin] using Gtips.total_order noG
  have Hsum : 1 + ∑ i, Htips.length i = n := by
    simpa only [Fintype.card_fin] using Htips.total_order noH
  have Gcount : 3 ≤ Fintype.card (T.neighborSet r) := by simpa only [Nat.card_eq_fintype_card] using hr
  have Hcount : 3 ≤ Fintype.card (U.neighborSet s) := by simpa only [Nat.card_eq_fintype_card] using hs
  have folded (a : ℕ) (ha : 0 < a) (hb : a < n) :
      legTail Gtips.length a + legTail Gtips.length (n-a) =
        legTail Htips.length a + legTail Htips.length (n-a) := by
    have hG := Gtips.oriented_size_counts noG a ha (hN.symm ▸ hb)
    have hH := Htips.oriented_size_counts noH a ha (hN.symm ▸ hb)
    rw [hN] at hG hH
    exact hG.symm.trans ((same_edge_side_counts profiles Ttree Utree a ha hb).trans hH)
  obtain ⟨e,he⟩ := folded_tail_recovers_lengths Gtips.length Htips.length n
    Gcount Hcount Gtips.length_pos Htips.length_pos Gsum Hsum folded
  exact ⟨legIso Gtips Htips noG noH e he⟩

end SpiderRecovery
