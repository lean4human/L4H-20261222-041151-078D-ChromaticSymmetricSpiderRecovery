import Mathlib

namespace SpiderRecovery

noncomputable def legTail {I : Type} [Fintype I] (L : I → ℕ) (a : ℕ) : ℕ :=
  Nat.card {i : I // a ≤ L i}

theorem leg_tail_antitone {I : Type} [Fintype I] (L : I → ℕ) : Antitone (legTail L) := by
  intro a b h
  exact Nat.card_le_card_of_injective (fun x : {i // b ≤ L i} => (⟨x.val, h.trans x.property⟩ : {i // a ≤ L i}))
    (fun x y eq => Subtype.ext (congrArg (fun z : {i : I // a ≤ L i} => z.val) eq))

theorem leg_tail_zero {I : Type} [Fintype I] (L : I → ℕ) (a : ℕ)
    (h : ∀ i, L i < a) : legTail L a = 0 := by
  have _ : IsEmpty {i : I // a ≤ L i} := ⟨fun x => (h x.val).not_ge x.property⟩
  simp [legTail]

theorem leg_tail_one {I : Type} [Fintype I] (L : I → ℕ) (a : ℕ)
    (i : I) (hi : a ≤ L i) (other : ∀ j, j ≠ i → L j < a) : legTail L a = 1 := by
  apply Nat.card_eq_one_iff_exists.mpr
  refine ⟨⟨i,hi⟩, fun j => Subtype.ext ?_⟩
  by_contra h
  exact (other j.val h).not_ge j.property

theorem sum_two_legs {I : Type} [Fintype I] (L : I → ℕ) {i j : I} (hne : i ≠ j) :
    L i + L j ≤ ∑ k, L k := by
  classical
  calc
    _ = ∑ k ∈ ({i,j} : Finset I), L k := by simp [hne]
    _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.subset_univ _)

theorem sum_three_legs {I : Type} [Fintype I] (L : I → ℕ) {i j k : I}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    L i + L j + L k ≤ ∑ q, L q := by
  classical
  calc
    _ = ∑ q ∈ ({i,j,k} : Finset I), L q := by simp [hij, hik, hjk, add_assoc]
    _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.subset_univ _)

theorem exists_third_leg {I : Type} [Fintype I] (h : 3 ≤ Fintype.card I) (i j : I) (hne : i ≠ j) :
    ∃ k, k ≠ i ∧ k ≠ j := by
  classical
  by_contra! absent
  have sub : (Finset.univ : Finset I) ⊆ {i,j} := fun x _ => by
    by_cases hx : x = i
    · simp [hx]
    · simp [absent x hx]
  have hc := Finset.card_le_card sub
  simp [hne] at hc
  omega

theorem long_leg_signature {I : Type} [Fintype I] (L : I → ℕ) (n a : ℕ)
    (hcount : 3 ≤ Fintype.card I) (hpos : ∀ i, 0 < L i) (sum : 1 + ∑ i, L i = n)
    (half : 2 * a < n) (i : I) (long : n - a ≤ L i) :
    legTail L a = 1 ∧ legTail L (n - a) = 1 ∧
    ∃ j, 0 < j ∧ j < a ∧ legTail L j + legTail L (n - j) = 1 := by
  have small (k : I) (unequal : k ≠ i) : L k < a := by
    have hs := sum_two_legs L (Ne.symm unequal)
    omega
  let j := n - L i - 1
  have bound (k : I) (unequal : k ≠ i) : L k < j := by
    obtain ⟨z, hzi, hzk⟩ := exists_third_leg hcount i k (Ne.symm unequal)
    have hsum := sum_three_legs L (Ne.symm unequal) (Ne.symm hzi) (Ne.symm hzk)
    have hz := hpos z
    omega
  have _ : Nontrivial I := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨k, hki⟩ := exists_ne i
  have hj : 0 < j := (hpos k).trans (bound k hki)
  have hja : j < a := by omega
  have hf : legTail L (n - j) = 0 := by
    apply leg_tail_zero
    intro k
    by_cases eq : k = i
    · subst k
      have hi := hpos i
      omega
    · have hk := bound k eq
      omega
  refine ⟨leg_tail_one L a i (by omega) small,
    leg_tail_one L (n-a) i long (fun k hk => (small k hk).trans_le (by omega)),
    j, hj, hja, ?_⟩
  rw [leg_tail_one L j i (by omega) bound, hf]

open Classical in
theorem folded_tail_low {I : Type} [Fintype I] (L : I → ℕ) (n a : ℕ)
    (hcount : 3 ≤ Fintype.card I) (hpos : ∀ i, 0 < L i) (sum : 1 + ∑ i, L i = n)
    (half : 2 * a < n) :
    legTail L a = if legTail L a + legTail L (n-a) = 2 ∧
      (∃ j, 0 < j ∧ j < a ∧ legTail L j + legTail L (n-j) = 1)
      then 1 else legTail L a + legTail L (n-a) := by
  classical
  by_cases h : ∃ i, n-a ≤ L i
  · obtain ⟨i, hi⟩ := h
    obtain ⟨h1,h2,h3⟩ := long_leg_signature L n a hcount hpos sum half i hi
    simp [h1, h2, h3]
  · have zero : legTail L (n-a) = 0 := leg_tail_zero _ _ (fun i => Nat.lt_of_not_ge (fun hi => h ⟨i,hi⟩))
    by_cases eq : legTail L a = 2
    · have no_prev : ¬ ∃ j, 0 < j ∧ j < a ∧ legTail L j + legTail L (n-j) = 1 := by
        rintro ⟨j, _, hj, h1⟩
        have ge := leg_tail_antitone L hj.le
        omega
      simp [zero, eq, no_prev]
    · simp [zero, eq]

theorem folded_tail_determines_tails {I J : Type} [Fintype I] [Fintype J]
    (L : I → ℕ) (M : J → ℕ) (n : ℕ)
    (iCount : 3 ≤ Fintype.card I) (jCount : 3 ≤ Fintype.card J)
    (iPos : ∀ i, 0 < L i) (jPos : ∀ j, 0 < M j)
    (iSum : 1 + ∑ i, L i = n) (jSum : 1 + ∑ j, M j = n)
    (folded : ∀ a, 0 < a → a < n → legTail L a + legTail L (n-a) = legTail M a + legTail M (n-a)) :
    ∀ a, 0 < a → legTail L a = legTail M a := by
  classical
  have low (a : ℕ) (ha : 0 < a) (hHalf : 2 * a < n) : legTail L a = legTail M a := by
    rw [folded_tail_low L n a iCount iPos iSum hHalf, folded_tail_low M n a jCount jPos jSum hHalf]
    rw [folded a ha (by omega)]
    have earlierOne :
        (∃ j, 0 < j ∧ j < a ∧ legTail L j + legTail L (n-j) = 1) ↔
        (∃ j, 0 < j ∧ j < a ∧ legTail M j + legTail M (n-j) = 1) := by
      apply exists_congr fun j => ?_
      apply and_congr_right
      intro hj
      apply and_congr_right
      intro hja
      rw [folded j hj (by omega)]
    simp only [earlierOne]
  intro a ha
  by_cases hn : a < n
  · have h := folded a ha hn
    rcases lt_trichotomy (2*a) n with lo | mid | hi
    · exact low a ha lo
    · have middle : n-a = a := by omega
      rw [middle] at h
      omega
    · have complement := low (n-a) (by omega) (by omega)
      omega
  · have large {K : Type} [Fintype K] (F : K → ℕ) (sum : 1 + ∑ i, F i = n) (k : K) :
        F k < a := by
      have le : F k ≤ ∑ i, F i :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
      omega
    rw [leg_tail_zero L a (large L iSum), leg_tail_zero M a (large M jSum)]

theorem leg_length_multiplicity {I : Type} [Fintype I] (L : I → ℕ) (a : ℕ) :
    Nat.card {i : I // L i = a} = legTail L a - legTail L (a+1) := by
  classical
  let p (x : {i : I // a ≤ L i}) := a+1 ≤ L x.val
  let yes : Subtype p ≃ {i : I // a+1 ≤ L i} :=
    ⟨fun x => ⟨x.val.val, x.property⟩, fun x => ⟨⟨x.val, by have := x.property; omega⟩, x.property⟩,
      fun _ => rfl, fun _ => rfl⟩
  let no : {x : {i : I // a ≤ L i} // ¬p x} ≃ {i : I // L i = a} :=
    ⟨fun x => ⟨x.val.val, by
        have h₁ := x.val.property
        have h₂ : ¬ a+1 ≤ L x.val.val := x.property
        omega⟩,
      fun x => ⟨⟨x.val, x.property.ge⟩, by dsimp [p]; rw [x.property]; omega⟩,
      fun _ => rfl, fun _ => rfl⟩
  have eq := Nat.card_congr (Equiv.sumCompl p)
  rw [Nat.card_sum, Nat.card_congr yes, Nat.card_congr no] at eq
  unfold legTail
  omega

theorem folded_tail_recovers_lengths {I J : Type} [Fintype I] [Fintype J]
    (L : I → ℕ) (M : J → ℕ) (n : ℕ)
    (iCount : 3 ≤ Fintype.card I) (jCount : 3 ≤ Fintype.card J)
    (iPos : ∀ i, 0 < L i) (jPos : ∀ j, 0 < M j)
    (iSum : 1 + ∑ i, L i = n) (jSum : 1 + ∑ j, M j = n)
    (folded : ∀ a, 0 < a → a < n → legTail L a + legTail L (n-a) = legTail M a + legTail M (n-a)) :
    ∃ e : I ≃ J, ∀ i, M (e i) = L i := by
  classical
  have tails := folded_tail_determines_tails L M n iCount jCount iPos jPos iSum jSum folded
  have same (a : ℕ) :
      Nat.card {i : I // L i = a} = Nat.card {j : J // M j = a} := by
    by_cases ha : 0 < a
    · rw [leg_length_multiplicity, leg_length_multiplicity, tails a ha, tails (a+1) (by omega)]
    · have hI : IsEmpty {i : I // L i = a} := ⟨fun ⟨i, hi⟩ => ha (hi ▸ iPos i)⟩
      have hJ : IsEmpty {j : J // M j = a} := ⟨fun ⟨j, hj⟩ => ha (hj ▸ jPos j)⟩
      let _ := hI
      let _ := hJ
      simp
  let fibers (a : ℕ) : {i : I // L i = a} ≃ {j : J // M j = a} :=
    Fintype.equivOfCardEq (by simpa only [Nat.card_eq_fintype_card] using same a)
  let e := (Equiv.sigmaFiberEquiv L).symm.trans
    ((Equiv.sigmaCongrRight fibers).trans (Equiv.sigmaFiberEquiv M))
  exact ⟨e, fun i => (fibers (L i) ⟨i,rfl⟩).property⟩

end SpiderRecovery
