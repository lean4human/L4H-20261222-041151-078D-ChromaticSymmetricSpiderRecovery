import Mathlib

namespace SpiderRecovery

theorem sum_squares_le_square_sum {V : Type} (s : Finset V) (x : V → ℕ) :
    (∑ i ∈ s, x i ^ 2) ≤ (∑ i ∈ s, x i) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s notIn ih =>
    rw [Finset.sum_insert notIn, Finset.sum_insert notIn]
    nlinarith [Nat.zero_le (x a * ∑ i ∈ s, x i)]

theorem unique_positive_of_moments {V : Type} [Fintype V] (x : V → ℕ)
    (nonzero : 0 < ∑ i : V, x i)
    (equal : (∑ i : V, x i ^ 2) = (∑ i : V, x i) ^ 2) :
    ∃! i, 0 < x i := by
  classical
  have existsPos : ∃ i : V, 0 < x i := by
    by_contra! absent
    have zero : ∀ i, x i = 0 := fun i => Nat.eq_zero_of_le_zero (absent i)
    simp [zero] at nonzero
  obtain ⟨i, pos⟩ := existsPos
  refine ⟨i, pos, ?_⟩
  intro j positive
  by_contra! different
  let rest := (Finset.univ : Finset V).erase i
  have jRest : j ∈ rest := Finset.mem_erase.mpr ⟨different, Finset.mem_univ _⟩
  have restPos : 0 < ∑ k ∈ rest, x k :=
    positive.trans_le (Finset.single_le_sum (fun _ _ => Nat.zero_le _) jRest)
  have firstSplit : (∑ k ∈ rest, x k) + x i = ∑ k : V, x k :=
    Finset.sum_erase_add _ x (Finset.mem_univ i)
  have secondSplit : (∑ k ∈ rest, x k ^ 2) + x i ^ 2 = ∑ k : V, x k ^ 2 :=
    Finset.sum_erase_add _ (fun k => x k ^ 2) (Finset.mem_univ i)
  have bound := sum_squares_le_square_sum rest x
  rw [← firstSplit, ← secondSplit] at equal
  nlinarith [Nat.mul_pos restPos pos]

theorem moments_of_unique_positive {V : Type} [Fintype V] (x : V → ℕ)
    (unique : ∃! i, 0 < x i) :
    0 < (∑ i : V, x i) ∧ (∑ i : V, x i ^ 2) = (∑ i : V, x i) ^ 2 := by
  classical
  obtain ⟨i, pos, only⟩ := unique
  have restZero (j : V) (jNe : j ≠ i) : x j = 0 := by
    by_contra! nonzero
    exact jNe (only j (Nat.pos_of_ne_zero nonzero))
  have linear : (∑ j : V, x j) = x i :=
    Finset.sum_eq_single i (fun j _ different => restZero j different) (by simp)
  have quadratic : (∑ j : V, x j ^ 2) = x i ^ 2 :=
    Finset.sum_eq_single i (fun j _ different => by simp [restZero j different]) (by simp)
  exact ⟨linear ▸ pos, by rw [linear, quadratic]⟩

noncomputable def leafMarker (d : ℕ) : ℕ := if d = 1 then 1 else 0

theorem degree_moments {V : Type} [Fintype V] (d : V → ℕ) (positive : ∀ i, 0 < d i) :
    (∑ i : V, d i) + (∑ i : V, leafMarker (d i)) =
      2 * Fintype.card V + ∑ i : V, (d i - 2) ∧
    (∑ i : V, d i ^ 2) + 3 * (∑ i : V, leafMarker (d i)) =
      (∑ i : V, (d i - 2) ^ 2) + 4 * (∑ i : V, (d i - 2)) + 4 * Fintype.card V := by
  have first (i : V) : d i + leafMarker (d i) = 2 + (d i - 2) := by
    have pos := positive i
    by_cases one : d i = 1
    · simp [leafMarker, one]
    · simp [leafMarker, one]
      omega
  have second (i : V) :
      d i ^ 2 + 3 * leafMarker (d i) = (d i - 2) ^ 2 + 4 * (d i - 2) + 4 := by
    have pos := positive i
    by_cases one : d i = 1
    · simp [leafMarker, one]
    · have sum : d i = (d i - 2) + 2 := by omega
      simp only [leafMarker, one, ite_false, Nat.mul_zero, Nat.add_zero]
      nlinarith [congrArg (· ^ 2) sum]
  constructor
  · calc
      _ = ∑ i : V, (d i + leafMarker (d i)) := Finset.sum_add_distrib.symm
      _ = ∑ i : V, (2 + (d i - 2)) := Finset.sum_congr rfl (fun i _ => first i)
      _ = _ := by simp [Finset.sum_add_distrib, Nat.mul_comm]
  · calc
      _ = ∑ i : V, (d i ^ 2 + 3 * leafMarker (d i)) := by
        rw [Finset.mul_sum, Finset.sum_add_distrib]
      _ = ∑ i : V, ((d i - 2) ^ 2 + 4 * (d i - 2) + 4) :=
        Finset.sum_congr rfl (fun i _ => second i)
      _ = _ := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
          nsmul_eq_mul, Nat.mul_comm 4 (Fintype.card V)]
        rfl

theorem spider_degree_criterion {V W : Type} [Fintype V] [Fintype W]
    (d : V → ℕ) (e : W → ℕ) (dp : ∀ v, 0 < d v) (ep : ∀ w, 0 < e w)
    (sameOrder : Fintype.card V = Fintype.card W)
    (sameSum : (∑ v : V, d v) = ∑ w : W, e w)
    (sameLeaves : (∑ v : V, leafMarker (d v)) = ∑ w : W, leafMarker (e w))
    (sameSquare : (∑ v : V, d v ^ 2) = ∑ w : W, e w ^ 2)
    (spider : ∃! v, 3 ≤ d v) :
    ∃! w, 3 ≤ e w := by
  have dm := degree_moments d dp
  have em := degree_moments e ep
  have linear : (∑ v : V, (d v - 2)) = ∑ w : W, (e w - 2) := by
    have a := dm.1
    have b := em.1
    omega
  have quadratic : (∑ v : V, (d v - 2) ^ 2) = ∑ w : W, (e w - 2) ^ 2 := by
    have a := dm.2
    have b := em.2
    omega
  have asPositive : ∃! v, 0 < d v - 2 := by
    convert spider using 1
    funext v
    apply propext
    omega
  obtain ⟨positive, equality⟩ := moments_of_unique_positive (fun v => d v - 2) asPositive
  rw [linear] at positive
  rw [linear, quadratic] at equality
  have unique := unique_positive_of_moments (fun w => e w - 2) positive equality
  convert unique using 1
  funext w
  apply propext
  omega

end SpiderRecovery
