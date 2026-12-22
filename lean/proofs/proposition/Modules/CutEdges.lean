import Mathlib
import ConnectedCuts

open SimpleGraph Sym2

namespace SpiderRecovery

theorem crossing_of_walk {V : Type} {G : SimpleGraph V} {s : Set V} {u v : V}
    (p : G.Walk u v) (hu : u ∈ s) (hv : v ∉ s) :
    ∃ x ∈ s, ∃ y ∉ s, G.Adj x y := by
  classical
  induction p with
  | nil => exact (hv hu).elim
  | @cons x y z h q ih =>
    by_cases hy : y ∈ s
    · exact ih hy hv
    · exact ⟨x, hu, y, hy, h⟩

theorem connected_sides_unique_crossing {V : Type} (G : SimpleGraph V) (hG : G.IsTree)
    (s : Set V) (h : ConnectedSides G s) :
    ∃! a : V × V, a.1 ∈ s ∧ a.2 ∉ s ∧ G.Adj a.1 a.2 := by
  obtain ⟨⟨x, hx⟩⟩ := h.1.nonempty
  obtain ⟨⟨y, hy⟩⟩ := h.2.nonempty
  obtain ⟨p⟩ := hG.connected x y
  obtain ⟨u, hu, v, hv, e⟩ := crossing_of_walk p hx hy
  refine ⟨(u,v), ⟨hu,hv,e⟩, ?_⟩
  rintro ⟨u',v'⟩ ⟨hu',hv',e'⟩
  by_contra hne
  let deleted := G.deleteEdges {s(u, v)}
  have no_left {a b : V} (ha : a ∈ s) (hb : b ∈ s) : s(a,b) ≠ s(u,v) := by
    intro eq
    rcases Sym2.eq_iff.mp eq with ⟨-, rfl⟩ | ⟨rfl, -⟩
    · exact hv hb
    · exact hv ha
  have no_right {a b : V} (ha : a ∉ s) (hb : b ∉ s) : s(a,b) ≠ s(u,v) := by
    intro eq
    rcases Sym2.eq_iff.mp eq with ⟨rfl, -⟩ | ⟨-, rfl⟩
    · exact ha hu
    · exact hb hu
  let left : G.induce s →g deleted :=
    ⟨Subtype.val, fun {a b} hab => deleteEdges_adj.mpr ⟨hab, no_left a.property b.property⟩⟩
  let right : G.induce sᶜ →g deleted :=
    ⟨Subtype.val, fun {a b} hab => deleteEdges_adj.mpr ⟨hab, no_right a.property b.property⟩⟩
  have edge : deleted.Adj u' v' := by
    refine deleteEdges_adj.mpr ⟨e', ?_⟩
    intro he
    rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp he) with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact hne rfl
    · exact hv hu'
  have l : deleted.Reachable u u' := (h.1 ⟨u,hu⟩ ⟨u',hu'⟩).map left
  have r : deleted.Reachable v' v := (h.2 ⟨v',hv'⟩ ⟨v,hv⟩).map right
  have no_path := isBridge_iff.mp (isAcyclic_iff_forall_adj_isBridge.mp hG.isAcyclic e)
  exact no_path (l.trans (edge.reachable.trans r))

theorem reach_either_after_delete {V : Type} {G : SimpleGraph V} (u v : V) {x y : V}
    (p : G.Walk x y)
    (hx : (G.deleteEdges {s(u,v)}).Reachable u x ∨ (G.deleteEdges {s(u,v)}).Reachable v x) :
    (G.deleteEdges {s(u,v)}).Reachable u y ∨ (G.deleteEdges {s(u,v)}).Reachable v y := by
  classical
  induction p with
  | nil => exact hx
  | @cons a b c h q ih =>
    apply ih
    by_cases he : s(a,b) = s(u,v)
    · rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact Or.inr (Reachable.refl _)
      · exact Or.inl (Reachable.refl _)
    · have hab : (G.deleteEdges {s(u,v)}).Adj a b :=
        deleteEdges_adj.mpr ⟨h, fun hm => he (Set.mem_singleton_iff.mp hm)⟩
      exact hx.imp (fun hr => hr.trans hab.reachable) (fun hr => hr.trans hab.reachable)

def edgeSide {V : Type} (G : SimpleGraph V) (u v : V) : Set V :=
  {x | (G.deleteEdges {s(u,v)}).Reachable u x}

theorem edge_side_connected {V : Type} (G : SimpleGraph V) (hG : G.IsTree)
    {u v : V} (h : G.Adj u v) :
    ConnectedSides G (edgeSide G u v) := by
  let D := G.deleteEdges {s(u,v)}
  have hno : ¬ D.Reachable u v :=
    isBridge_iff.mp (isAcyclic_iff_forall_adj_isBridge.mp hG.isAcyclic h)
  have hleft : (D.connectedComponentMk u).supp = edgeSide G u v := by
    ext x
    rw [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq]
    exact ⟨Reachable.symm, Reachable.symm⟩
  have hright : (D.connectedComponentMk v).supp = (edgeSide G u v)ᶜ := by
    ext x
    rw [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq]
    constructor
    · intro hv hu
      exact hno (hu.trans hv)
    · intro hx
      obtain ⟨p⟩ := hG.connected u x
      exact ((reach_either_after_delete u v p (.inl (Reachable.refl _))).resolve_left hx).symm
  have leftConnected := (D.connectedComponentMk u).connected_toSimpleGraph
  have rightConnected := (D.connectedComponentMk v).connected_toSimpleGraph
  change (D.induce (D.connectedComponentMk u).supp).Connected at leftConnected
  change (D.induce (D.connectedComponentMk v).supp).Connected at rightConnected
  rw [hleft] at leftConnected
  rw [hright] at rightConnected
  have leD : D ≤ G := deleteEdges_le _
  exact ⟨leftConnected.mono (fun _ _ hd => leD hd),
    rightConnected.mono (fun _ _ hd => leD hd)⟩

theorem edge_side_eq_of_unique_crossing {V : Type} (G : SimpleGraph V) (s : Set V)
    {u v : V} (hu : u ∈ s) (hv : v ∉ s)
    (h : (G.induce s).Connected)
    (only : ∀ x ∈ s, ∀ y ∉ s, G.Adj x y → (x,y) = (u,v)) :
    edgeSide G u v = s := by
  let D := G.deleteEdges {s(u,v)}
  have no_cross {x y : V} (adj : D.Adj x y) (hx : x ∈ s) : y ∈ s := by
    by_contra hy
    have h := deleteEdges_adj.mp adj
    have he := congrArg (fun a : V × V => s(a.1,a.2)) (only x hx y hy h.1)
    exact h.2 (Set.mem_singleton_iff.mpr he)
  have stay {x y : V} (p : D.Walk x y) (hx : x ∈ s) : y ∈ s := by
    induction p with
    | nil => exact hx
    | cons adj q ih => exact ih (no_cross adj hx)
  let within : G.induce s →g D := ⟨Subtype.val, fun {a b} adj => by
    refine deleteEdges_adj.mpr ⟨adj, ?_⟩
    intro he
    rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp he) with he | he
    · exact hv (he.2 ▸ b.property)
    · exact hv (he.1 ▸ a.property)⟩
  ext x
  exact ⟨fun hr => stay hr.some hu, fun hx => (h ⟨u,hu⟩ ⟨x,hx⟩).map within⟩

theorem cut_side_edge_equivalence {V : Type} (G : SimpleGraph V) (hG : G.IsTree) (a : ℕ) :
    Nonempty ({s : CutSide V a // ConnectedSides G s.val} ≃
      {e : V × V // G.Adj e.1 e.2 ∧ Nat.card (edgeSide G e.1 e.2) = a}) := by
  classical
  let cutFromEdge (e : {e : V × V // G.Adj e.1 e.2 ∧ Nat.card (edgeSide G e.1 e.2) = a}) :
      {s : CutSide V a // ConnectedSides G s.val} :=
    ⟨⟨edgeSide G e.val.1 e.val.2, e.property.2⟩, edge_side_connected G hG e.property.1⟩
  have existsEdge (s : {s : CutSide V a // ConnectedSides G s.val}) :
      ∃ e, cutFromEdge e = s := by
    obtain ⟨⟨u,v⟩, ⟨hu,hv,e⟩, only⟩ := connected_sides_unique_crossing G hG s.val.val s.property
    have he := edge_side_eq_of_unique_crossing G s.val.val hu hv s.property.1
      (fun x hx y hy hxy => only (x,y) ⟨hx,hy,hxy⟩)
    refine ⟨⟨(u,v), e, by simpa [he] using s.val.property⟩, ?_⟩
    exact Subtype.ext (Subtype.ext he)
  have inj : Function.Injective cutFromEdge := by
    intro e f eq
    have same : edgeSide G e.val.1 e.val.2 = edgeSide G f.val.1 f.val.2 :=
      congrArg (fun s => s.val.val) eq
    let s := edgeSide G e.val.1 e.val.2
    have member (g : {e : V × V // G.Adj e.1 e.2 ∧ Nat.card (edgeSide G e.1 e.2) = a}) :
        g.val.1 ∈ edgeSide G g.val.1 g.val.2 ∧ g.val.2 ∉ edgeSide G g.val.1 g.val.2 :=
      ⟨Reachable.refl _, isBridge_iff.mp (isAcyclic_iff_forall_adj_isBridge.mp hG.isAcyclic g.property.1)⟩
    obtain ⟨c, _, unique⟩ := connected_sides_unique_crossing G hG s (cutFromEdge e).property
    have e' := unique e.val ⟨(member e).1, (member e).2, e.property.1⟩
    have f' := unique f.val ⟨by dsimp only [s]; rw [same]; exact (member f).1,
      by dsimp only [s]; rw [same]; exact (member f).2, f.property.1⟩
    exact Subtype.ext (e'.trans f'.symm)
  exact ⟨(Equiv.ofBijective cutFromEdge ⟨inj, existsEdge⟩).symm⟩

theorem same_edge_side_counts {n m : ℕ} {T : SimpleGraph (Fin n)} {U : SimpleGraph (Fin m)}
    (h : SameProfiles T U) (hT : T.IsTree) (hU : U.IsTree) (a : ℕ)
    (ha : 0 < a) (hb : a < n) :
    Nat.card {e : Fin n × Fin n // T.Adj e.1 e.2 ∧ Nat.card (edgeSide T e.1 e.2) = a} =
      Nat.card {e : Fin m × Fin m // U.Adj e.1 e.2 ∧ Nat.card (edgeSide U e.1 e.2) = a} := by
  obtain ⟨equivT⟩ := cut_side_edge_equivalence T hT a
  obtain ⟨equivU⟩ := cut_side_edge_equivalence U hU a
  exact (Nat.card_congr equivT).symm.trans
    ((same_connected_cut_counts h hT.isAcyclic hU.isAcyclic a ha hb).trans (Nat.card_congr equivU))

end SpiderRecovery
