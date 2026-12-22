import Mathlib
import SplitPalettes
import TreeColorings

open SimpleGraph

namespace SpiderRecovery

abbrev leftSide {V C : Type} {G : SimpleGraph V} (f : Proper G (C ⊕ C)) : Set V :=
  SpiderPartitions.leftSide f

theorem same_palette_count {n m k : ℕ} {T : SimpleGraph (Fin n)} {U : SimpleGraph (Fin m)}
    (h : SameProfiles T U) (hk : 0 < k) (a : ℕ) :
    Nat.card {f : Proper T (Fin k ⊕ Fin k) // Nat.card (leftSide f) = a} =
      Nat.card {f : Proper U (Fin k ⊕ Fin k) // Nat.card (leftSide f) = a} := by
  let select (c : Fin (k + k)) : Prop := (finSumFinEquiv.symm c : Fin k ⊕ Fin k).isLeft
  let P (d : Fin (k + k) → ℕ) := (∑ i : Subtype select, d i.val) = a
  have count {b : ℕ} (G : SimpleGraph (Fin b)) :
      Nat.card {f : Proper G (Fin k ⊕ Fin k) // Nat.card (leftSide f) = a} =
        Nat.card {f : Proper G (Fin (k + k)) // P (profile f.val)} := by
    let renumber : Proper G (Fin k ⊕ Fin k) ≃ Proper G (Fin (k + k)) :=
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
    change _ = a ↔ (∑ i : Subtype select, profile (renumber f).val i.val) = a
    rw [he]
  rw [count T, count U]
  exact profile_predicate_card h (by omega) P (max n m) (le_max_left _ _) (le_max_right _ _)

theorem count_two_palettes {V : Type} [Finite V] (G : SimpleGraph V) (k a : ℕ) :
    Nat.card {f : Proper G (Fin k ⊕ Fin k) // Nat.card (leftSide f) = a} =
      ∑ s ∈ @Finset.univ _ (Fintype.ofFinite {s : Set V // Nat.card s = a}),
        Nat.card (Proper (G.induce s.val) (Fin k)) * Nat.card (Proper (G.induce s.valᶜ) (Fin k)) := by
  classical
  let _ := Fintype.ofFinite {s : Set V // Nat.card s = a}
  rw [← Nat.card_congr (Equiv.sigmaSubtypeFiberEquivSubtype
      (fun f : Proper G (Fin k ⊕ Fin k) => leftSide f)
      (q := fun s : Set V => Nat.card s = a) (fun _ => Iff.rfl)), Nat.card_sigma]
  apply Finset.sum_congr rfl
  intro s _
  rw [Nat.card_congr (SpiderPartitions.paletteSplit G s.val), Nat.card_prod]

end SpiderRecovery
