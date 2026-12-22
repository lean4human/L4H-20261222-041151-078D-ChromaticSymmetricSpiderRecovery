import Mathlib
import RootedLegs

open SimpleGraph Sym2

namespace SpiderRecovery

theorem edgeSide_reverse {V : Type} {G : SimpleGraph V} (tree : G.IsTree)
    {u v : V} (h : G.Adj u v) : edgeSide G v u = (edgeSide G u v)ᶜ := by
  let D := G.deleteEdges {s(u,v)}
  have no : ¬ D.Reachable u v := isBridge_iff.mp (isAcyclic_iff_forall_adj_isBridge.mp tree.isAcyclic h)
  ext x
  change (G.deleteEdges {s(v,u)}).Reachable v x ↔ ¬ D.Reachable u x
  rw [Sym2.eq_swap]
  constructor
  · intro hv hu
    exact no (hu.trans hv.symm)
  · intro hu
    obtain ⟨p⟩ := tree.connected u x
    exact (reach_either_after_delete u v p (.inl (Reachable.refl _))).resolve_left hu

def LegTips.tailSide {V : Type} {G : SimpleGraph V} {tree : G.IsTree} {r : V}
    (tips : LegTips tree r) (z : LegSlot tips) : Set V :=
  {v | ∃ k : Fin (tips.length z.1), z.2.val ≤ k.val ∧ tips.child ⟨z.1,k⟩ = v}

theorem LegTips.child_in_tail {V : Type} [Fintype V] {G : SimpleGraph V} {tree : G.IsTree} {r : V}
    (tips : LegTips tree r) (nonbranch : ∀ v, v ≠ r → Nat.card (G.neighborSet v) < 3)
    (z w : LegSlot tips) :
    tips.child w ∈ tips.tailSide z ↔ w.1 = z.1 ∧ z.2.val ≤ w.2.val := by
  let e := tips.vertexEquiv nonbranch
  constructor
  · rintro ⟨k,hk,he⟩
    have h : (⟨z.1,k⟩ : LegSlot tips) = w := Option.some.inj (e.injective he)
    exact ⟨(congrArg Sigma.fst h).symm, (congrArg (fun s : LegSlot tips => s.2.val) h) ▸ hk⟩
  · rintro ⟨hi,hk⟩
    rcases z with ⟨i,k⟩
    rcases w with ⟨j,l⟩
    change j = i at hi
    subst j
    exact ⟨l,hk,rfl⟩

theorem LegTips.parent_in_tail {V : Type} [Fintype V] {G : SimpleGraph V} {tree : G.IsTree} {r : V}
    (tips : LegTips tree r) (nonbranch : ∀ v, v ≠ r → Nat.card (G.neighborSet v) < 3)
    (z w : LegSlot tips) :
    tips.parent w ∈ tips.tailSide z ↔ w.1 = z.1 ∧ z.2.val < w.2.val := by
  by_cases h0 : w.2.val = 0
  · have hroot : tips.parent w = r := by simp [LegTips.parent,h0]
    rw [hroot, h0]
    simp only [Nat.not_lt_zero, and_false, iff_false]
    rintro ⟨k,_,hk⟩
    exact tips.vertex_ne_root z.1 k hk
  · let k : Fin (tips.length w.1) := ⟨w.2.val - 1, by have := w.2.isLt; omega⟩
    have hpred : tips.parent w = tips.child ⟨w.1,k⟩ := by
      change (rootWalk tree r (tips.tip w.1)).getVert w.2.val =
        (rootWalk tree r (tips.tip w.1)).getVert (w.2.val - 1 + 1)
      rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero h0)]
    rw [hpred, tips.child_in_tail nonbranch]
    change (_ ∧ z.2.val ≤ w.2.val - 1) ↔ _
    apply and_congr_right
    intro _
    omega

theorem LegTips.tail_crossing {V : Type} [Fintype V] {G : SimpleGraph V} {tree : G.IsTree} {r : V}
    (tips : LegTips tree r) (nonbranch : ∀ v, v ≠ r → Nat.card (G.neighborSet v) < 3)
    (z : LegSlot tips) {u v : V} (e : G.Adj u v)
    (hu : u ∈ tips.tailSide z) (hv : v ∉ tips.tailSide z) :
    (u,v) = (tips.child z,tips.parent z) := by
  have hd := tree.dist_eq_dist_add_one_of_adj r e
  rw [← rootWalk_length_eq_dist tree r u, ← rootWalk_length_eq_dist tree r v] at hd
  rcases hd with up | down
  · obtain ⟨w,hw⟩ := (tips.outwardEquiv nonbranch).surjective ⟨(v,u),e.symm,by dsimp; omega⟩
    have eq : (tips.parent w,tips.child w) = (v,u) := congrArg Subtype.val hw
    have h1 : tips.child w ∈ tips.tailSide z := by
      rw [show tips.child w = u from congrArg Prod.snd eq]
      exact hu
    have h2 : tips.parent w ∉ tips.tailSide z := by
      rw [show tips.parent w = v from congrArg Prod.fst eq]
      exact hv
    rw [tips.child_in_tail nonbranch] at h1
    rw [tips.parent_in_tail nonbranch] at h2
    have same : w = z := by
      rcases z with ⟨i,k⟩
      rcases w with ⟨j,l⟩
      obtain ⟨(hij : j = i), hle⟩ := h1
      subst j
      have hkl : l = k := Fin.ext (by
        change k.val ≤ l.val at hle
        have hn : ¬ k.val < l.val := fun h => h2 ⟨rfl,h⟩
        omega)
      subst l
      rfl
    subst w
    exact Prod.ext (congrArg Prod.snd eq).symm (congrArg Prod.fst eq).symm
  · obtain ⟨w,hw⟩ := (tips.outwardEquiv nonbranch).surjective ⟨(u,v),e,by dsimp; omega⟩
    have eq : (tips.parent w,tips.child w) = (u,v) := congrArg Subtype.val hw
    have h1 : tips.parent w ∈ tips.tailSide z := by
      rw [show tips.parent w = u from congrArg Prod.fst eq]
      exact hu
    have h2 : tips.child w ∉ tips.tailSide z := by
      rw [show tips.child w = v from congrArg Prod.snd eq]
      exact hv
    rw [tips.parent_in_tail nonbranch] at h1
    rw [tips.child_in_tail nonbranch] at h2
    exact (h2 ⟨h1.1,h1.2.le⟩).elim

theorem LegTips.tail_is_edgeSide {V : Type} [Fintype V] {G : SimpleGraph V} {tree : G.IsTree} {r : V}
    (tips : LegTips tree r) (nonbranch : ∀ v, v ≠ r → Nat.card (G.neighborSet v) < 3)
    (z : LegSlot tips) :
    tips.tailSide z = edgeSide G (tips.child z) (tips.parent z) := by
  let u := tips.child z
  let v := tips.parent z
  let D := G.deleteEdges {s(u,v)}
  have hu : u ∈ tips.tailSide z := (tips.child_in_tail nonbranch z z).mpr ⟨rfl,le_rfl⟩
  have hv : v ∉ tips.tailSide z := fun h => (Nat.lt_irrefl _) ((tips.parent_in_tail nonbranch z z).mp h).2
  have sameSide {x y : V} (adj : D.Adj x y) (hx : x ∈ tips.tailSide z) : y ∈ tips.tailSide z := by
    by_contra hy
    have hd := deleteEdges_adj.mp adj
    have he := tips.tail_crossing nonbranch z hd.1 hx hy
    exact hd.2 (Set.mem_singleton_iff.mpr (congrArg (fun p : V × V => s(p.1,p.2)) he))
  have walk_stays {x y : V} (p : D.Walk x y) (hx : x ∈ tips.tailSide z) : y ∈ tips.tailSide z := by
    induction p with
    | nil => exact hx
    | cons e p ih => exact ih (sameSide e hx)
  ext x
  change x ∈ tips.tailSide z ↔ D.Reachable u x
  refine ⟨?_, fun h => walk_stays h.some hu⟩
  intro hx
  obtain ⟨p⟩ := tree.connected u x
  apply (reach_either_after_delete u v p (.inl (Reachable.refl _))).resolve_right
  intro h
  exact hv (walk_stays h.symm.some hx)

theorem LegTips.card_tail {V : Type} [Fintype V] {G : SimpleGraph V} {tree : G.IsTree} {r : V}
    (tips : LegTips tree r) (nonbranch : ∀ v, v ≠ r → Nat.card (G.neighborSet v) < 3)
    (z : LegSlot tips) :
    Nat.card (tips.tailSide z) = tips.length z.1 - z.2.val := by
  classical
  let e := tips.vertexEquiv nonbranch
  let k (j : Fin (tips.length z.1 - z.2.val)) : Fin (tips.length z.1) :=
    ⟨z.2.val+j.val, by have := j.isLt; omega⟩
  let f (j : Fin (tips.length z.1 - z.2.val)) : tips.tailSide z :=
    ⟨tips.child ⟨z.1,k j⟩,k j,by dsimp [k]; omega,rfl⟩
  have hI : Function.Injective f := by
    intro a b he
    have he' : e (some ⟨z.1,k a⟩) = e (some ⟨z.1,k b⟩) := congrArg Subtype.val he
    have hx := Option.some.inj (e.injective he')
    have hi := congrArg (fun z : LegSlot tips => z.2.val) hx
    apply Fin.ext
    change z.2.val+a.val = z.2.val+b.val at hi
    omega
  have hS : Function.Surjective f := by
    rintro ⟨v,k,hk,hv⟩
    let j : Fin (tips.length z.1 - z.2.val) := ⟨k.val-z.2.val, by have := k.isLt; omega⟩
    refine ⟨j,Subtype.ext ?_⟩
    have he : (⟨z.2.val+j.val, by have := j.isLt; omega⟩ : Fin (tips.length z.1)) = k := Fin.ext (by
      change z.2.val + (k.val-z.2.val) = k.val
      omega)
    change tips.child ⟨z.1, _⟩ = v
    exact (congrArg (fun q => tips.child ⟨z.1,q⟩) he).trans hv
  exact (Nat.card_congr (Equiv.ofBijective f ⟨hI,hS⟩).symm).trans (Nat.card_fin _)

theorem LegTips.slot_side_sizes {V : Type} [Fintype V] {G : SimpleGraph V} {tree : G.IsTree} {r : V}
    (tips : LegTips tree r) (nonbranch : ∀ v, v ≠ r → Nat.card (G.neighborSet v) < 3)
    (z : LegSlot tips) :
    Nat.card (edgeSide G (tips.child z) (tips.parent z)) = tips.length z.1 - z.2.val ∧
    Nat.card (edgeSide G (tips.parent z) (tips.child z)) =
      Nat.card V - (tips.length z.1 - z.2.val) := by
  have size := tips.card_tail nonbranch z
  rw [tips.tail_is_edgeSide nonbranch z] at size
  refine ⟨size,?_⟩
  rw [edgeSide_reverse tree (tips.parent_adj_child z).symm]
  have c := card_compl_add (edgeSide G (tips.child z) (tips.parent z))
  omega

theorem slot_counts {I : Type} [Fintype I] (L : I → ℕ) (a : ℕ) (ha : 0 < a) :
    Nat.card {z : Σ i : I, Fin (L i) // L z.1-z.2.val = a} = legTail L a := by
  classical
  apply Nat.card_congr
  refine ⟨fun z => ⟨z.val.1,by have := z.property; omega⟩,
    fun i => ⟨⟨i.val,⟨L i.val-a, by have := i.property; omega⟩⟩, by
      have := i.property
      change L i.val-(L i.val-a) = a
      omega⟩,?_,fun _ => rfl⟩
  rintro ⟨⟨i,k⟩,hk⟩
  apply Subtype.ext
  have he : L i-a = k.val := by
    change L i-k.val = a at hk
    have := k.isLt
    omega
  apply Sigma.ext (rfl : i = i)
  exact heq_of_eq (Fin.ext he)

open Classical in
theorem LegTips.oriented_size_counts {V : Type} [Fintype V] {G : SimpleGraph V}
    {tree : G.IsTree} {r : V}
    (tips : LegTips tree r) (nonbranch : ∀ v, v ≠ r → Nat.card (G.neighborSet v) < 3)
    (a : ℕ) (ha : 0 < a) (hb : a < Nat.card V) :
    Nat.card {p : V × V // G.Adj p.1 p.2 ∧ Nat.card (edgeSide G p.1 p.2) = a} =
      legTail tips.length a + legTail tips.length (Nat.card V-a) := by
  classical
  let A := {z : LegSlot tips // tips.length z.1-z.2.val = a}
  let B := {z : LegSlot tips // tips.length z.1-z.2.val = Nat.card V-a}
  let E := {p : V × V // G.Adj p.1 p.2 ∧ Nat.card (edgeSide G p.1 p.2) = a}
  let e := tips.outwardEquiv nonbranch
  have hchild (z : LegSlot tips) : (rootWalk tree r (tips.child z)).length = z.2.val + 1 :=
    (tips.vertex_path_data z.1 z.2).1
  have hsmall (z : LegSlot tips) : tips.length z.1-z.2.val ≤ Nat.card V := by
    have card := tips.slot_side_sizes nonbranch z
    have c := card_compl_add (edgeSide G (tips.child z) (tips.parent z))
    omega
  let f : A ⊕ B → E
    | .inl z => ⟨(tips.child z.val,tips.parent z.val),(tips.parent_adj_child z.val).symm,
      (tips.slot_side_sizes nonbranch z.val).1.trans z.property⟩
    | .inr z => ⟨(tips.parent z.val,tips.child z.val),tips.parent_adj_child z.val, by
      rw [(tips.slot_side_sizes nonbranch z.val).2,z.property]
      omega⟩
  have inj : Function.Injective f := by
    intro x y eq
    have he := congrArg (fun p : E => p.val) eq
    rcases x with z | z <;> rcases y with w | w
    · apply congrArg Sum.inl
      apply Subtype.ext
      apply e.injective
      exact Subtype.ext (Prod.ext (congrArg Prod.snd he) (congrArg Prod.fst he))
    · have h1 : tips.child z.val = tips.parent w.val := congrArg Prod.fst he
      have h2 : tips.parent z.val = tips.child w.val := congrArg Prod.snd he
      have l1 := congrArg (fun x => (rootWalk tree r x).length) h1
      have l2 := congrArg (fun x => (rootWalk tree r x).length) h2
      rw [hchild,tips.parent_length] at l1 l2
      omega
    · have h1 : tips.parent z.val = tips.child w.val := congrArg Prod.fst he
      have h2 : tips.child z.val = tips.parent w.val := congrArg Prod.snd he
      have l1 := congrArg (fun x => (rootWalk tree r x).length) h1
      have l2 := congrArg (fun x => (rootWalk tree r x).length) h2
      rw [hchild,tips.parent_length] at l1 l2
      omega
    · apply congrArg Sum.inr
      apply Subtype.ext
      apply e.injective
      exact Subtype.ext he
  have surj : Function.Surjective f := by
    rintro ⟨⟨x,y⟩,adj,size⟩
    have hd := tree.dist_eq_dist_add_one_of_adj r (show G.Adj x y from adj)
    rw [← rootWalk_length_eq_dist tree r x, ← rootWalk_length_eq_dist tree r y] at hd
    rcases hd with h | h
    · obtain ⟨z,hz⟩ := e.surjective ⟨(y,x),adj.symm,by dsimp; omega⟩
      have eq : (tips.parent z,tips.child z) = (y,x) := congrArg Subtype.val hz
      have hc : tips.child z = x := congrArg Prod.snd eq
      have hp : tips.parent z = y := congrArg Prod.fst eq
      have hs := (tips.slot_side_sizes nonbranch z).1
      rw [hc,hp] at hs
      refine ⟨.inl ⟨z,hs.symm.trans size⟩, Subtype.ext (Prod.ext hc hp)⟩
    · obtain ⟨z,hz⟩ := e.surjective ⟨(x,y),adj,by dsimp; omega⟩
      have eq : (tips.parent z,tips.child z) = (x,y) := congrArg Subtype.val hz
      have hp : tips.parent z = x := congrArg Prod.fst eq
      have hc : tips.child z = y := congrArg Prod.snd eq
      have hs := (tips.slot_side_sizes nonbranch z).2
      rw [hp,hc] at hs
      have bound := hsmall z
      have hs' : Nat.card (edgeSide G x y) = a := size
      refine ⟨.inr ⟨z,by omega⟩, Subtype.ext (Prod.ext hp hc)⟩
  rw [← Nat.card_congr (Equiv.ofBijective f ⟨inj,surj⟩), Nat.card_sum]
  exact congrArg₂ (· + ·) (slot_counts tips.length a ha)
    (slot_counts tips.length (Nat.card V-a) (by omega))

end SpiderRecovery
