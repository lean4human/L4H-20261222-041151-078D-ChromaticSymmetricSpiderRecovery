import Mathlib
import ConnectedCuts

open SimpleGraph

namespace SpiderRecovery

theorem connected_compl_singleton_iff_degree_one {V : Type} [Fintype V] [Nontrivial V]
    (G : SimpleGraph V) (tree : G.IsTree) (v : V) :
    (G.induce ({v}ᶜ : Set V)).Connected ↔ Nat.card (G.neighborSet v) = 1 := by
  classical
  rw [Nat.card_eq_fintype_card, G.card_neighborSet_eq_degree]
  refine ⟨?_, tree.connected.induce_compl_singleton_of_degree_eq_one⟩
  intro conn
  obtain ⟨w, hw⟩ := exists_ne v
  obtain ⟨u, edge⟩ := (tree.connected v w).nonempty_neighborSet_left hw.symm
  refine degree_eq_one_iff_existsUnique_adj.mpr ⟨u, edge, ?_⟩
  intro t ht
  let s : Set V := {v}ᶜ
  let us : s := ⟨u, edge.ne.symm⟩
  let ts : s := ⟨t, ht.ne.symm⟩
  obtain ⟨q, hq⟩ := conn.exists_isPath us ts
  let inclusion : G.induce s →g G := ⟨Subtype.val, id⟩
  let q' : G.Walk u t := q.map inclusion
  have hq' : q'.IsPath := hq.map Subtype.val_injective
  have absent : v ∉ q'.support := by
    rw [show q'.support = q.support.map inclusion from q.support_map inclusion]
    intro hm
    obtain ⟨a, _, ha⟩ := List.mem_map.mp hm
    exact a.property ha
  have hpath : (Walk.cons edge q').IsPath := hq'.cons absent
  have only := tree.isAcyclic.eq_snd_of_adj_start hpath ht (Walk.end_mem_support _)
  exact only.trans (Walk.snd_cons q' edge)

theorem card_leaves_eq_singleton_cuts {V : Type} [Fintype V] [Nontrivial V]
    (G : SimpleGraph V) (tree : G.IsTree) :
    Nat.card {v : V // Nat.card (G.neighborSet v) = 1} =
      Nat.card {s : CutSide V 1 // ConnectedSides G s.val} := by
  classical
  let base : V ≃ CutSide V 1 :=
    Equiv.ofBijective
      (fun v => ⟨{v}, by change ({v} : Set V).ncard = 1; simp⟩) (by
        constructor
        · intro x y h
          have he := congrArg Subtype.val h
          simpa using he
        · intro s
          obtain ⟨v, hv⟩ := Set.ncard_eq_one.mp s.property
          exact ⟨v, Subtype.ext hv.symm⟩)
  apply Nat.card_congr
  apply Equiv.subtypeEquiv base
  intro v
  change Nat.card (G.neighborSet v) = 1 ↔ ConnectedSides G {v}
  have singleton : (G.induce ({v} : Set V)).Connected :=
    Connected.of_subsingleton
  exact ⟨fun h => ⟨singleton, (connected_compl_singleton_iff_degree_one G tree v).mpr h⟩,
    fun h => (connected_compl_singleton_iff_degree_one G tree v).mp h.2⟩

theorem same_leaf_counts {n m : ℕ} {T : SimpleGraph (Fin n)} {U : SimpleGraph (Fin m)}
    (h : SameProfiles T U) (hT : T.IsTree) (hU : U.IsTree) (hn : 1 < n) :
    Nat.card {v : Fin n // Nat.card (T.neighborSet v) = 1} =
      Nat.card {v : Fin m // Nat.card (U.neighborSet v) = 1} := by
  have eq := same_order h (by omega)
  subst m
  have _ : Nontrivial (Fin n) := Fintype.one_lt_card_iff_nontrivial.mp (by simpa using hn)
  rw [card_leaves_eq_singleton_cuts T hT, card_leaves_eq_singleton_cuts U hU]
  exact same_connected_cut_counts h hT.isAcyclic hU.isAcyclic 1 (by decide) hn

end SpiderRecovery
