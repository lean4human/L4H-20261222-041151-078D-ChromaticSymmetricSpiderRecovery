import Mathlib
import ProfileCounts
import TreeColorings
import TwoPalettes

open SimpleGraph

namespace SpiderRecovery

abbrev CutSide (V : Type) (a : ℕ) := {s : Set V // Nat.card s = a}

abbrev ConnectedSides {V : Type} (G : SimpleGraph V) (s : Set V) :=
  (G.induce s).Connected ∧ (G.induce sᶜ).Connected

theorem card_compl_add {V : Type} [Finite V] (s : Set V) :
    Nat.card s + Nat.card (↥sᶜ) = Nat.card V := by
  classical
  rw [← Nat.card_sum, Nat.card_congr (Equiv.Set.sumCompl s)]

theorem card_component_eq_one {V : Type} [Finite V] (G : SimpleGraph V) :
    Nat.card G.ConnectedComponent = 1 ↔ G.Connected := by
  rw [Nat.card_eq_one_iff_unique]
  constructor
  · rintro ⟨hsub, ⟨c⟩⟩
    have _ : Nonempty V := c.ind fun v => ⟨v⟩
    exact ⟨fun x y => ConnectedComponent.exact (hsub.elim _ _)⟩
  · intro h
    have _ := h.nonempty
    exact ⟨h.preconnected.subsingleton_connectedComponent, inferInstance⟩

noncomputable def cutWeight {V : Type} (G : SimpleGraph V) (s : Set V) (k : ℕ) : ℕ :=
  let c := Nat.card (G.induce s).ConnectedComponent
  let d := Nat.card (G.induce sᶜ).ConnectedComponent
  k ^ (c + d - 2) * (k - 1) ^ ((Nat.card s - c) + (Nat.card (↥sᶜ) - d))

theorem nonempty_sides {V : Type} [Finite V] (s : Set V)
    (hs : 0 < Nat.card s) (ht : Nat.card s < Nat.card V) :
    Nonempty s ∧ Nonempty (↥sᶜ) := by
  have hcard := card_compl_add s
  exact ⟨(Nat.card_pos_iff.mp hs).1, (Nat.card_pos_iff.mp (by omega)).1⟩

theorem normalized_palette_count {V : Type} [Finite V] (G : SimpleGraph V)
    (hG : G.IsAcyclic) (k a : ℕ) (ha : 0 < a) (hb : a < Nat.card V) :
    Nat.card {f : Proper G (Fin k ⊕ Fin k) // Nat.card (leftSide f) = a} =
      k ^ 2 * ∑ s ∈ @Finset.univ (CutSide V a) (Fintype.ofFinite _), cutWeight G s.val k := by
  classical
  rw [count_two_palettes, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  obtain ⟨hLeft, hRight⟩ := nonempty_sides s.val (by rw [s.property]; exact ha) (by rw [s.property]; exact hb)
  have hc : 0 < Nat.card (G.induce s.val).ConnectedComponent := Nat.card_pos
  have hd : 0 < Nat.card (G.induce s.valᶜ).ConnectedComponent := Nat.card_pos
  rw [SpiderColorings.card_forest_colorings _ (hG.induce _),
    SpiderColorings.card_forest_colorings _ (hG.induce _)]
  unfold cutWeight
  dsimp only
  let c := Nat.card (G.induce s.val).ConnectedComponent
  let d := Nat.card (G.induce s.valᶜ).ConnectedComponent
  calc
    _ = k ^ (c + d) * (k - 1) ^ ((Nat.card s.val - c) + (Nat.card (↥s.valᶜ) - d)) := by
      change k ^ c * (k - 1) ^ (Nat.card s.val - c) *
        (k ^ d * (k - 1) ^ (Nat.card (↥s.valᶜ) - d)) = _
      rw [pow_add, pow_add]
      ac_rfl
    _ = _ := by
      rw [← mul_assoc, ← pow_add]
      congr 2
      omega

open Classical in
theorem cut_weight_mod {V : Type} [Finite V] (G : SimpleGraph V) (s : Set V)
    (hs : 0 < Nat.card s) (ht : Nat.card s < Nat.card V) (k : ℕ) (hk : 0 < k) :
    (cutWeight G s k : ZMod k) =
      (if ConnectedSides G s then 1 else 0) * (-1) ^ (Nat.card V - 2) := by
  classical
  obtain ⟨hLeft, hRight⟩ := nonempty_sides s hs ht
  let c := Nat.card (G.induce s).ConnectedComponent
  let d := Nat.card (G.induce sᶜ).ConnectedComponent
  have hc : 0 < c := Nat.card_pos
  have hd : 0 < d := Nat.card_pos
  have hcard := card_compl_add s
  have hminus : ((k - 1 : ℕ) : ZMod k) = -1 := by
    rw [Nat.cast_sub (by omega), ZMod.natCast_self, Nat.cast_one, zero_sub]
  unfold cutWeight
  push_cast
  change (k : ZMod k) ^ (c + d - 2) *
      ((k - 1 : ℕ) : ZMod k) ^ ((Nat.card s - c) + (Nat.card (↥sᶜ) - d)) = _
  rw [ZMod.natCast_self, hminus]
  by_cases h : ConnectedSides G s
  · have hc' : c = 1 := (card_component_eq_one _).mpr h.1
    have hd' : d = 1 := (card_component_eq_one _).mpr h.2
    rw [ite_eq_left h, hc', hd']
    have he : Nat.card s - 1 + (Nat.card (↥sᶜ) - 1) = Nat.card V - 2 := by omega
    rw [he]
    simp
  · have hpos : c + d - 2 ≠ 0 := by
      intro hz
      apply h
      exact ⟨(card_component_eq_one _).mp (by omega : c = 1),
        (card_component_eq_one _).mp (by omega : d = 1)⟩
    simp [h, zero_pow hpos]

theorem cut_weight_sum_mod {V : Type} [Finite V] (G : SimpleGraph V)
    (k a : ℕ) (hk : 0 < k) (ha : 0 < a) (hb : a < Nat.card V) :
    ↑(∑ s ∈ @Finset.univ (CutSide V a) (Fintype.ofFinite _), cutWeight G s.val k) =
      (Nat.card {s : CutSide V a // ConnectedSides G s.val} : ZMod k) *
        (-1) ^ (Nat.card V - 2) := by
  classical
  let _ := Fintype.ofFinite (CutSide V a)
  rw [Nat.cast_sum]
  simp_rw [fun s : CutSide V a => cut_weight_mod G s.val (by rw [s.property]; exact ha) (by rw [s.property]; exact hb) k hk]
  rw [← Finset.sum_mul]
  rw [show (∑ s : CutSide V a, if ConnectedSides G s.val then (1 : ZMod k) else 0) =
      (Nat.card {s : CutSide V a // ConnectedSides G s.val} : ZMod k) by
    rw [Finset.sum_boole, Nat.card_eq_fintype_card, Fintype.card_subtype]]

theorem same_connected_cut_counts {n m : ℕ} {T : SimpleGraph (Fin n)} {U : SimpleGraph (Fin m)}
    (h : SameProfiles T U) (hT : T.IsAcyclic) (hU : U.IsAcyclic) (a : ℕ)
    (ha : 0 < a) (hb : a < n) :
    Nat.card {s : CutSide (Fin n) a // ConnectedSides T s.val} =
      Nat.card {s : CutSide (Fin m) a // ConnectedSides U s.val} := by
  have order := same_order h (by omega)
  subst m
  classical
  let k := Nat.card (CutSide (Fin n) a) + 1
  have hk : 0 < k := Nat.succ_pos _
  have hb' : a < Nat.card (Fin n) := by simpa using hb
  have eq := same_palette_count h hk a
  rw [normalized_palette_count T hT k a ha hb', normalized_palette_count U hU k a ha hb'] at eq
  have hs := Nat.eq_of_mul_eq_mul_left (pow_pos hk 2) eq
  have equiv := congrArg (fun x : ℕ => (x : ZMod k)) hs
  rw [cut_weight_sum_mod T k a hk ha hb', cut_weight_sum_mod U k a hk ha hb'] at equiv
  have unit : IsUnit ((-1 : ZMod k) ^ (Nat.card (Fin n) - 2)) := (isUnit_one.neg).pow _
  have hmod := (ZMod.natCast_eq_natCast_iff' _ _ k).mp (unit.mul_right_cancel equiv)
  have hlt (G : SimpleGraph (Fin n)) : Nat.card {s : CutSide (Fin n) a // ConnectedSides G s.val} < k :=
    Nat.lt_succ_of_le (Nat.card_le_card_of_injective _ Subtype.val_injective)
  simpa only [Nat.mod_eq_of_lt (hlt T), Nat.mod_eq_of_lt (hlt U)] using hmod

end SpiderRecovery
