import Mathlib
import ConnectedCuts
import RightUnique

open SimpleGraph SpiderRecovery

namespace SpiderPartitions

noncomputable def inducedWeight {V : Type} (G : SimpleGraph V) (s : Set V) (k : ℕ) : ℕ :=
  let c := Nat.card (G.induce s).ConnectedComponent
  k ^ (c-1) * (k-1) ^ (Nat.card s - c)

theorem induced_palette_normalized {V : Type} [Finite V] (G : SimpleGraph V)
    (hG : G.IsAcyclic) (k a : ℕ) (ha : 0 < a) :
    Nat.card {f : Proper G (Fin k ⊕ Fin (Nat.card V-a)) //
      Nat.card (leftSide f) = a ∧ RightUnique f.val} =
    (k * Nat.card (Fin (Nat.card V-a) ↪ Fin (Nat.card V-a))) *
      ∑ s ∈ @Finset.univ (CutSide V a) (Fintype.ofFinite _), inducedWeight G s.val k := by
  classical
  rw [count_restricted_palettes, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  have hs : 0 < Nat.card s.val := by rw [s.property]; exact ha
  have _ : Nonempty (↥s.val) := (Nat.card_pos_iff.mp hs).1
  have hc : 0 < Nat.card (G.induce s.val).ConnectedComponent := Nat.card_pos
  have hcomp := card_compl_add s.val
  have hsize : Nat.card (↥s.valᶜ) = Nat.card V - a := by
    rw [s.property] at hcomp
    omega
  let _ := Fintype.ofFinite (↥s.valᶜ)
  let e : ↥s.valᶜ ≃ Fin (Nat.card V-a) :=
    Fintype.equivOfCardEq (by simpa only [Nat.card_eq_fintype_card, Fintype.card_fin] using hsize)
  rw [Nat.card_congr (Equiv.embeddingCongr e (Equiv.refl _)),
    SpiderColorings.card_forest_colorings _ (hG.induce _)]
  unfold inducedWeight
  dsimp only
  rw [show k ^ Nat.card (G.induce s.val).ConnectedComponent =
      k * k ^ (Nat.card (G.induce s.val).ConnectedComponent - 1) by
        conv_lhs => rw [show Nat.card (G.induce s.val).ConnectedComponent =
          Nat.card (G.induce s.val).ConnectedComponent - 1 + 1 by omega, pow_succ']
  ]
  ac_rfl

open Classical in
theorem induced_weight_mod {V : Type} [Finite V] (G : SimpleGraph V) (s : Set V)
    (hs : 0 < Nat.card s) (k : ℕ) (hk : 0 < k) :
    (inducedWeight G s k : ZMod k) =
      (if (G.induce s).Connected then 1 else 0) * (-1) ^ (Nat.card s - 1) := by
  have _ : Nonempty (↥s) := (Nat.card_pos_iff.mp hs).1
  let c := Nat.card (G.induce s).ConnectedComponent
  have hc : 0 < c := Nat.card_pos
  have hminus : ((k - 1 : ℕ) : ZMod k) = -1 := by
    rw [Nat.cast_sub (by omega), ZMod.natCast_self, Nat.cast_one, zero_sub]
  unfold inducedWeight
  push_cast
  change (k : ZMod k) ^ (c - 1) * ((k - 1 : ℕ) : ZMod k) ^ (Nat.card s - c) = _
  rw [ZMod.natCast_self, hminus]
  by_cases h : (G.induce s).Connected
  · have he : c = 1 := (card_component_eq_one _).mpr h
    rw [ite_eq_left h, he]
    simp
  · have hpos : c - 1 ≠ 0 := by
      intro hz
      exact h ((card_component_eq_one _).mp (by omega : c = 1))
    simp [h, zero_pow hpos]

theorem induced_weight_sum_mod {V : Type} [Finite V] (G : SimpleGraph V)
    (k a : ℕ) (hk : 0 < k) (ha : 0 < a) :
    ↑(∑ s ∈ @Finset.univ (CutSide V a) (Fintype.ofFinite _), inducedWeight G s.val k) =
      (Nat.card {s : CutSide V a // (G.induce s.val).Connected} : ZMod k) * (-1) ^ (a - 1) := by
  classical
  let _ := Fintype.ofFinite (CutSide V a)
  have point (s : CutSide V a) : (inducedWeight G s.val k : ZMod k) =
      (if (G.induce s.val).Connected then 1 else 0) * (-1) ^ (a - 1) := by
    rw [induced_weight_mod G s.val (by rw [s.property]; exact ha) k hk, s.property]
  rw [Nat.cast_sum]
  simp_rw [point]
  rw [← Finset.sum_mul]
  rw [show (∑ s : CutSide V a, if (G.induce s.val).Connected then (1 : ZMod k) else 0) =
      (Nat.card {s : CutSide V a // (G.induce s.val).Connected} : ZMod k) by
    rw [Finset.sum_boole, Nat.card_eq_fintype_card, Fintype.card_subtype]]

theorem same_induced_connected_counts {n m : ℕ} {T : SimpleGraph (Fin n)} {U : SimpleGraph (Fin m)}
    (h : SameProfiles T U) (hT : T.IsAcyclic) (hU : U.IsAcyclic) (a : ℕ)
    (ha : 0 < a) (hb : a ≤ n) :
    Nat.card {s : CutSide (Fin n) a // (T.induce s.val).Connected} =
      Nat.card {s : CutSide (Fin m) a // (U.induce s.val).Connected} := by
  have order := same_order h (by omega)
  subst m
  classical
  let k := Nat.card (CutSide (Fin n) a) + 1
  let l := Nat.card (Fin n) - a
  have hk : 0 < k := Nat.succ_pos _
  have eq := equal_restricted_palette_counts (l := l) h hk a
  rw [induced_palette_normalized T hT k a ha, induced_palette_normalized U hU k a ha] at eq
  have _ : Nonempty (Fin l ↪ Fin l) := ⟨Function.Embedding.refl _⟩
  have hs := Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hk (Nat.card_pos (α := Fin l ↪ Fin l))) eq
  have equiv := congrArg (fun x : ℕ => (x : ZMod k)) hs
  rw [induced_weight_sum_mod T k a hk ha, induced_weight_sum_mod U k a hk ha] at equiv
  have unit : IsUnit ((-1 : ZMod k) ^ (a - 1)) := (isUnit_one.neg).pow _
  have hmod := (ZMod.natCast_eq_natCast_iff' _ _ k).mp (unit.mul_right_cancel equiv)
  have hlt (G : SimpleGraph (Fin n)) : Nat.card {s : CutSide (Fin n) a // (G.induce s.val).Connected} < k :=
    Nat.lt_succ_of_le (Nat.card_le_card_of_injective _ Subtype.val_injective)
  simpa only [Nat.mod_eq_of_lt (hlt T), Nat.mod_eq_of_lt (hlt U)] using hmod

end SpiderPartitions
