import Mathlib
import Target

open SimpleGraph

namespace ChromaticStar

abbrev Profile {n k : ℕ} (G : SimpleGraph (Fin n)) (d : Fin k → ℕ) :=
  {f : Fin n → Fin k // (∀ v w, G.Adj v w → f v ≠ f w) ∧
    ∀ i, Nat.card {v : Fin n // f v = i} = d i}

private theorem sum_fiber_sizes {n k : ℕ} (f : Fin n → Fin k) :
    (∑ i, Nat.card {v : Fin n // f v = i}) = n := by
  classical
  let partition : (Σ i : Fin k, {v : Fin n // f v = i}) ≃ Fin n :=
    { toFun := fun p => p.2.1
      invFun := fun v => ⟨f v, v, rfl⟩
      left_inv := by rintro ⟨i,v,h⟩; subst i; rfl
      right_inv := fun _ => rfl }
  simpa [Fintype.card_sigma, Nat.card_eq_fintype_card] using Fintype.card_congr partition

private theorem star_of_singleton_color {n : ℕ} {G : SimpleGraph (Fin n)}
    (connected : G.Preconnected) (f : Fin n → Fin 2)
    (proper : ∀ v w, G.Adj v w → f v ≠ f w)
    (one : Nat.card {v : Fin n // f v = 0} = 1) :
    ∃ root, G = starGraph root := by
  obtain ⟨root, unique⟩ := Nat.card_eq_one_iff_exists.mp one
  have rootZero : f root.val = 0 := root.property
  have zero_iff (v : Fin n) : f v = 0 ↔ v = root.val :=
    ⟨fun h => congrArg Subtype.val (unique ⟨v,h⟩), fun h => h.symm ▸ rootZero⟩
  have outColor {v : Fin n} (outside : v ≠ root.val) : f v = 1 := by
    have nonzero := fun (z : f v = 0) => outside ((zero_iff v).mp z)
    have le : (f v).val < 2 := (f v).isLt
    apply Fin.ext
    have valNe : (f v).val ≠ 0 := fun eq => nonzero (Fin.ext eq)
    omega
  have adjacent {v : Fin n} (outside : v ≠ root.val) : G.Adj v root.val := by
    obtain ⟨w, edge⟩ := (connected v root.val).nonempty_neighborSet_left outside
    change G.Adj v w at edge
    by_contra missing
    have unequal : w ≠ root.val := fun equal => missing (equal ▸ edge)
    exact proper v w edge ((outColor outside).trans (outColor unequal).symm)
  refine ⟨root.val, ?_⟩
  ext v w
  rw [starGraph_adj]
  constructor
  · intro edge
    refine ⟨edge.ne, ?_⟩
    by_contra! none
    exact proper v w edge ((outColor none.1).trans (outColor none.2).symm)
  · rintro ⟨different, left | right⟩
    · subst v
      exact (adjacent different.symm).symm
    · subst w
      exact adjacent different

/-- A connected graph with the same coloring profiles as a finite star is that star. -/
theorem star_recovery {n m : ℕ} (root : Fin n) (U : SimpleGraph (Fin m))
    (connected : U.Preconnected)
    (profiles : ∀ (k : ℕ), 0 < k → ∀ d : Fin k → ℕ,
      Nat.card (Profile (starGraph root) d) = Nat.card (Profile U d)) :
    Nonempty (starGraph root ≃g U) := by
  classical
  let color (v : Fin n) : Fin 2 := if v = root then 0 else 1
  let sizes (j : Fin 2) := Nat.card {v : Fin n // color v = j}
  have proper : ∀ v w, (starGraph root).Adj v w → color v ≠ color w := by
    intro v w adj
    obtain ⟨different, hv | hw⟩ := starGraph_adj.mp adj
    · subst v
      simp [color, different.symm]
    · subst w
      simp [color, different]
  have count : 0 < Nat.card (Profile (starGraph root) sizes) := by
    let _ : Nonempty (Profile (starGraph root) sizes) := ⟨⟨color,proper,fun _ => rfl⟩⟩
    exact Nat.card_pos
  have countU : 0 < Nat.card (Profile U sizes) := (profiles 2 (by decide) sizes) ▸ count
  obtain ⟨g⟩ := (Nat.card_ne_zero.mp countU.ne').1
  have orderEq : n = m := by
    have sumG := sum_fiber_sizes g.val
    simp_rw [g.property.2] at sumG
    exact (sum_fiber_sizes color).symm.trans sumG
  subst m
  have one : sizes 0 = 1 := by
    refine Nat.card_eq_one_iff_exists.mpr ⟨⟨root,by simp [color]⟩, ?_⟩
    intro v
    apply Subtype.ext
    by_contra neq
    simpa [color, neq] using v.property
  obtain ⟨u, equality⟩ := star_of_singleton_color connected g.val g.property.1
    ((g.property.2 0).trans one)
  rw [equality]
  let e : Fin n ≃ Fin n := Equiv.swap root u
  refine ⟨{ toEquiv := e, map_rel_iff' := ?_ }⟩
  intro v w
  have eRoot : e root = u := Equiv.swap_apply_left root u
  have goesToRoot (x : Fin n) : e x = u ↔ x = root := by
    rw [← eRoot, e.apply_eq_iff_eq]
  simp only [starGraph_adj, goesToRoot]
  exact and_congr_left fun _ => not_congr (e.apply_eq_iff_eq)

end ChromaticStar

#print axioms ChromaticStar.star_recovery
