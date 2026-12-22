import Mathlib
import TripleCounts
import FoldedLegs
import CutEdges

open SimpleGraph SpiderPartitions

namespace SpiderRecovery

theorem three_neighbors {V : Type} [Fintype V] {G : SimpleGraph V} {v a b c : V}
    (ha : G.Adj v a) (hb : G.Adj v b) (hc : G.Adj v c)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    3 ≤ Nat.card (G.neighborSet v) := by
  have hs : ({a,b,c} : Set V) ⊆ G.neighborSet v :=
    Set.insert_subset ha (Set.insert_subset hb (Set.singleton_subset_iff.mpr hc))
  have hle := Nat.card_le_card_of_injective (Set.inclusion hs) (Set.inclusion_injective hs)
  rwa [card_three_vertices hab hac hbc] at hle

theorem paths_agree_along_leg {V : Type} [Fintype V] {G : SimpleGraph V} {r x y : V}
    (nonbranch : ∀ v, v ≠ r → Nat.card (G.neighborSet v) < 3)
    {p : G.Walk r x} {q : G.Walk r y} (hp : p.IsPath) (hq : q.IsPath)
    (first : p.snd = q.snd) (k : ℕ) (hk : k ≤ p.length) (hk' : k ≤ q.length) :
    p.getVert k = q.getVert k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    match k with
    | 0 => simp
    | 1 => exact first
    | j + 2 =>
      have prev : p.getVert (j+1) = q.getVert (j+1) :=
        ih (j+1) (by omega) (by omega) (by omega)
      have prevprev : p.getVert j = q.getVert j :=
        ih j (by omega) (by omega) (by omega)
      have back : G.Adj (p.getVert (j+1)) (p.getVert j) :=
        (p.adj_getVert_succ (by omega)).symm
      have forward : G.Adj (p.getVert (j+1)) (p.getVert (j+2)) :=
        p.adj_getVert_succ (by omega)
      have other : G.Adj (p.getVert (j+1)) (q.getVert (j+2)) :=
        prev.symm ▸ q.adj_getVert_succ (by omega)
      have hn₁ : p.getVert j ≠ p.getVert (j+2) := by
        intro he
        have hj : j = j+2 := hp.getVert_injOn (by change j ≤ p.length; omega) hk he
        omega
      have hn₂ : p.getVert j ≠ q.getVert (j+2) := by
        intro he
        rw [prevprev] at he
        have hj : j = j+2 := hq.getVert_injOn (by change j ≤ q.length; omega) hk' he
        omega
      have hn₀ : p.getVert (j+1) ≠ r := by
        intro he
        have hj := (hp.getVert_eq_start_iff (by omega : j+1 ≤ p.length)).mp he
        omega
      by_contra hn
      exact (nonbranch _ hn₀).not_ge (three_neighbors back forward other hn₁ hn₂ hn)

noncomputable def rootWalk {V : Type} {G : SimpleGraph V} (tree : G.IsTree) (r x : V) : G.Walk r x :=
  (tree.existsUnique_path r x).exists.choose

theorem rootWalk_path {V : Type} {G : SimpleGraph V} (tree : G.IsTree) (r x : V) :
    (rootWalk tree r x).IsPath :=
  (tree.existsUnique_path r x).exists.choose_spec

theorem rootWalk_unique {V : Type} {G : SimpleGraph V} (tree : G.IsTree) {r x : V}
    {p : G.Walk r x} (hp : p.IsPath) : rootWalk tree r x = p :=
  (tree.existsUnique_path r x).unique (rootWalk_path tree r x) hp

theorem rootWalk_length_eq_dist {V : Type} {G : SimpleGraph V} (tree : G.IsTree) (r x : V) :
    (rootWalk tree r x).length = G.dist r x := by
  obtain ⟨p,hp,hl⟩ := (tree.connected r x).exists_path_of_dist
  rw [rootWalk_unique tree hp, hl]

theorem rootWalk_take {V : Type} {G : SimpleGraph V} (tree : G.IsTree) (r x : V) (k : ℕ) :
    rootWalk tree r ((rootWalk tree r x).getVert k) = (rootWalk tree r x).take k :=
  rootWalk_unique tree ((rootWalk_path tree r x).take k)

theorem rootWalk_adj_shorter {V : Type} {G : SimpleGraph V} (tree : G.IsTree)
    (r : V) {x y : V} (e : G.Adj x y)
    (shorter : (rootWalk tree r x).length < (rootWalk tree r y).length) :
    rootWalk tree r y = (rootWalk tree r x).concat e := by
  let p := rootWalk tree r x
  let q := rootWalk tree r y
  have hp := rootWalk_path tree r x
  have hq := rootWalk_path tree r y
  have hx : x ∈ q.support := by
    by_contra hn
    have hy := tree.isAcyclic.mem_support_of_ne_mem_support_of_adj_of_isPath hp hq e hn
    have he := tree.isAcyclic.path_concat hq hp e.symm hy
    rw [he, Walk.length_concat] at shorter
    omega
  exact tree.isAcyclic.path_concat hp hq e hx

theorem rootWalk_first_neighbor {V : Type} {G : SimpleGraph V} (tree : G.IsTree) (r : V) {x : V}
    (e : G.Adj r x) : (rootWalk tree r x).snd = x := by
  rw [rootWalk_unique tree (Path.singleton e).isPath]
  exact Walk.snd_cons Walk.nil e

structure LegTips {V : Type} {G : SimpleGraph V} (tree : G.IsTree) (r : V) where
  tip : G.neighborSet r → V
  first : ∀ i, (rootWalk tree r (tip i)).snd = i.val
  maximal : ∀ i (x : V), (rootWalk tree r x).snd = i.val →
    (rootWalk tree r x).length ≤ (rootWalk tree r (tip i)).length

noncomputable def selectLegTips {V : Type} [Fintype V] {G : SimpleGraph V}
    (tree : G.IsTree) (r : V) : LegTips tree r := by
  classical
  have chooseTip (i : G.neighborSet r) :
      ∃ t, (rootWalk tree r t).snd = i.val ∧
        ∀ x, (rootWalk tree r x).snd = i.val →
          (rootWalk tree r x).length ≤ (rootWalk tree r t).length := by
    let s := (Finset.univ : Finset V).filter (fun x => (rootWalk tree r x).snd = i.val)
    have mem (x : V) : x ∈ s ↔ (rootWalk tree r x).snd = i.val := by simp [s]
    have has : s.Nonempty := ⟨i.val, (mem i.val).mpr (rootWalk_first_neighbor tree r i.property)⟩
    obtain ⟨t, ht, max⟩ := s.exists_max_image (fun x => (rootWalk tree r x).length) has
    exact ⟨t, (mem t).mp ht, fun x hx => max x ((mem x).mpr hx)⟩
  exact ⟨fun i => (chooseTip i).choose, fun i => (chooseTip i).choose_spec.1,
    fun i => (chooseTip i).choose_spec.2⟩

noncomputable def LegTips.length {V : Type} {G : SimpleGraph V} {tree : G.IsTree} {r : V}
    (tips : LegTips tree r) (i : G.neighborSet r) : ℕ :=
  (rootWalk tree r (tips.tip i)).length

theorem LegTips.length_pos {V : Type} {G : SimpleGraph V} {tree : G.IsTree} {r : V}
    (tips : LegTips tree r) (i : G.neighborSet r) : 0 < tips.length i := by
  by_contra hn
  have hz : (rootWalk tree r (tips.tip i)).length = 0 := Nat.eq_zero_of_not_pos hn
  have h0 := (rootWalk tree r (tips.tip i)).getVert_of_length_le (i := 1) (by omega)
  have he : r = tips.tip i := Walk.eq_of_length_eq_zero hz
  have hi := tips.first i
  change (rootWalk tree r (tips.tip i)).getVert 1 = i.val at hi
  exact i.property.ne (he.trans (h0.symm.trans hi))

abbrev LegCoords {V : Type} {G : SimpleGraph V} {tree : G.IsTree} {r : V} (tips : LegTips tree r) :=
  Option (Σ i : G.neighborSet r, Fin (tips.length i))

noncomputable def LegTips.vertex {V : Type} {G : SimpleGraph V} {tree : G.IsTree} {r : V}
    (tips : LegTips tree r) : LegCoords tips → V
  | none => r
  | some ⟨i,k⟩ => (rootWalk tree r (tips.tip i)).getVert (k.val+1)

theorem LegTips.vertex_path_data {V : Type} {G : SimpleGraph V} {tree : G.IsTree} {r : V}
    (tips : LegTips tree r) (i : G.neighborSet r) (k : Fin (tips.length i)) :
    (rootWalk tree r (tips.vertex (some ⟨i,k⟩))).length = k.val + 1 ∧
      (rootWalk tree r (tips.vertex (some ⟨i,k⟩))).snd = i.val := by
  have hle : k.val + 1 ≤ (rootWalk tree r (tips.tip i)).length := k.isLt
  change (rootWalk tree r ((rootWalk tree r (tips.tip i)).getVert (k.val+1))).length = _ ∧
    (rootWalk tree r ((rootWalk tree r (tips.tip i)).getVert (k.val+1))).snd = _
  rw [rootWalk_take, Walk.take_length, min_eq_left hle]
  refine ⟨rfl, ?_⟩
  change ((rootWalk tree r (tips.tip i)).take (k.val+1)).getVert 1 = i.val
  rw [Walk.take_getVert, min_eq_right (by omega)]
  exact tips.first i

theorem LegTips.vertex_ne_root {V : Type} {G : SimpleGraph V} {tree : G.IsTree} {r : V}
    (tips : LegTips tree r) (i : G.neighborSet r) (k : Fin (tips.length i)) :
    tips.vertex (some ⟨i,k⟩) ≠ r := by
  intro hr
  have h := (tips.vertex_path_data i k).1
  rw [hr, rootWalk_unique tree (Path.nil (G := G) (u := r)).isPath] at h
  change 0 = _ at h
  omega

noncomputable def LegTips.vertexEquiv {V : Type} [Fintype V] {G : SimpleGraph V} {tree : G.IsTree} {r : V}
    (tips : LegTips tree r) (nonbranch : ∀ v, v ≠ r → Nat.card (G.neighborSet v) < 3) :
    LegCoords tips ≃ V := by
  classical
  apply Equiv.ofBijective tips.vertex
  constructor
  · intro x y he
    rcases x with _ | ⟨i,k⟩ <;> rcases y with _ | ⟨j,l⟩
    · rfl
    · exact (tips.vertex_ne_root j l he.symm).elim
    · exact (tips.vertex_ne_root i k he).elim
    · have hi := (tips.vertex_path_data i k).2
      have hj := (tips.vertex_path_data j l).2
      rw [he] at hi
      have hij : i = j := Subtype.ext (hi.symm.trans hj)
      subst j
      have hk := (tips.vertex_path_data i k).1
      rw [he, (tips.vertex_path_data i l).1] at hk
      have hkl : k = l := Fin.ext (by omega)
      subst l
      rfl
  · intro x
    by_cases hr : x = r
    · exact ⟨none, hr.symm⟩
    let p := rootWalk tree r x
    have hp := rootWalk_path tree r x
    have hn : ¬p.Nil := Walk.not_nil_of_ne (Ne.symm hr)
    let i : G.neighborSet r := ⟨p.snd, p.adj_snd hn⟩
    have hpos : 0 < p.length := Walk.not_nil_iff_lt_length.mp hn
    have hle : p.length ≤ tips.length i := tips.maximal i x rfl
    let k : Fin (tips.length i) := ⟨p.length-1, by omega⟩
    refine ⟨some ⟨i,k⟩, ?_⟩
    have ha := paths_agree_along_leg nonbranch hp (rootWalk_path tree r (tips.tip i))
      ((tips.first i).symm) p.length le_rfl hle
    change (rootWalk tree r (tips.tip i)).getVert (p.length-1+1) = x
    rw [Nat.sub_add_cancel hpos, ← ha, Walk.getVert_length]

abbrev LegSlot {V : Type} {G : SimpleGraph V} {tree : G.IsTree} {r : V} (tips : LegTips tree r) :=
  Σ i : G.neighborSet r, Fin (tips.length i)

noncomputable def LegTips.child {V : Type} {G : SimpleGraph V} {tree : G.IsTree} {r : V}
    (tips : LegTips tree r) (z : LegSlot tips) : V := tips.vertex (some z)

noncomputable def LegTips.parent {V : Type} {G : SimpleGraph V} {tree : G.IsTree} {r : V}
    (tips : LegTips tree r) (z : LegSlot tips) : V :=
  (rootWalk tree r (tips.tip z.1)).getVert z.2.val

theorem LegTips.parent_length {V : Type} {G : SimpleGraph V} {tree : G.IsTree} {r : V}
    (tips : LegTips tree r) (z : LegSlot tips) :
    (rootWalk tree r (tips.parent z)).length = z.2.val := by
  have hl : z.2.val ≤ (rootWalk tree r (tips.tip z.1)).length := z.2.isLt.le
  rw [LegTips.parent, rootWalk_take, Walk.take_length, min_eq_left hl]

theorem LegTips.parent_adj_child {V : Type} {G : SimpleGraph V} {tree : G.IsTree} {r : V}
    (tips : LegTips tree r) (z : LegSlot tips) : G.Adj (tips.parent z) (tips.child z) :=
  (rootWalk tree r (tips.tip z.1)).adj_getVert_succ z.2.isLt

theorem LegTips.child_walk_concat {V : Type} {G : SimpleGraph V} {tree : G.IsTree} {r : V}
    (tips : LegTips tree r) (z : LegSlot tips) :
    rootWalk tree r (tips.child z) =
      (rootWalk tree r (tips.parent z)).concat (tips.parent_adj_child z) := by
  apply rootWalk_adj_shorter tree r
  change (rootWalk tree r (tips.parent z)).length < (rootWalk tree r (tips.vertex (some z))).length
  rw [tips.parent_length, (tips.vertex_path_data z.1 z.2).1]
  omega

theorem LegTips.parent_unique {V : Type} {G : SimpleGraph V} {tree : G.IsTree} {r : V}
    (tips : LegTips tree r) (z : LegSlot tips) {x : V} (edge : G.Adj x (tips.child z))
    (shorter : (rootWalk tree r x).length < (rootWalk tree r (tips.child z)).length) :
    x = tips.parent z := by
  have hx := rootWalk_adj_shorter tree r edge shorter
  have h := congrArg Walk.penultimate (hx.symm.trans (tips.child_walk_concat z))
  simpa only [Walk.penultimate_concat] using h

abbrev Outward {V : Type} {G : SimpleGraph V} (tree : G.IsTree) (r : V) :=
  {p : V × V // G.Adj p.1 p.2 ∧ (rootWalk tree r p.1).length < (rootWalk tree r p.2).length}

noncomputable def LegTips.outwardEquiv {V : Type} [Fintype V] {G : SimpleGraph V} {tree : G.IsTree} {r : V}
    (tips : LegTips tree r) (nonbranch : ∀ v, v ≠ r → Nat.card (G.neighborSet v) < 3) :
    LegSlot tips ≃ Outward tree r := by
  let f (z : LegSlot tips) : Outward tree r :=
    ⟨(tips.parent z,tips.child z),tips.parent_adj_child z, by
      change (rootWalk tree r (tips.parent z)).length < (rootWalk tree r (tips.vertex (some z))).length
      rw [tips.parent_length, (tips.vertex_path_data z.1 z.2).1]
      omega⟩
  let e := tips.vertexEquiv nonbranch
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · intro u v h
    have he : tips.child u = tips.child v := congrArg (fun p : Outward tree r => p.val.2) h
    exact Option.some.inj (e.injective he)
  · rintro ⟨⟨x,y⟩,adj,shorter⟩
    obtain ⟨c,hc⟩ := e.surjective y
    change tips.vertex c = y at hc
    cases c with
    | none =>
      have hroot : y = r := hc.symm
      change (rootWalk tree r x).length < (rootWalk tree r y).length at shorter
      rw [hroot, rootWalk_length_eq_dist tree r r, SimpleGraph.dist_self] at shorter
      omega
    | some z =>
      have hy : tips.child z = y := hc
      subst y
      exact ⟨z,Subtype.ext (Prod.ext (tips.parent_unique z adj shorter).symm rfl)⟩

open Classical in
theorem LegTips.total_order {V : Type} [Fintype V] {G : SimpleGraph V} {tree : G.IsTree} {r : V}
    (tips : LegTips tree r) (nonbranch : ∀ v, v ≠ r → Nat.card (G.neighborSet v) < 3) :
    1 + ∑ i, tips.length i = Fintype.card V := by
  classical
  have h := Nat.card_congr (tips.vertexEquiv nonbranch)
  change Nat.card (Option (Σ i : G.neighborSet r, Fin (tips.length i))) = Nat.card V at h
  simpa [Nat.card_eq_fintype_card, Fintype.card_sigma, Nat.add_comm] using h

end SpiderRecovery
