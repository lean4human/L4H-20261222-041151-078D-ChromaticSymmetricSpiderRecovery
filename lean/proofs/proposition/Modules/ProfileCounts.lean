import Mathlib

open SimpleGraph

namespace SpiderRecovery

abbrev Proper (G : SimpleGraph V) (C : Type) :=
  {f : V → C // ∀ v w, G.Adj v w → f v ≠ f w}

noncomputable def profile {V C : Type} (f : V → C) (i : C) : ℕ :=
  Nat.card {v : V // f v = i}

abbrev ProfileCount {V C : Type} (G : SimpleGraph V) (d : C → ℕ) :=
  {f : V → C // (∀ v w, G.Adj v w → f v ≠ f w) ∧ profile f = d}

abbrev SameProfiles {n m : ℕ} (T : SimpleGraph (Fin n)) (U : SimpleGraph (Fin m)) :=
  ∀ k : ℕ, 0 < k → ∀ d : Fin k → ℕ,
    Nat.card {f : Fin n → Fin k // (∀ v w, T.Adj v w → f v ≠ f w) ∧
      ∀ i, Nat.card {v : Fin n // f v = i} = d i} =
    Nat.card {f : Fin m → Fin k // (∀ v w, U.Adj v w → f v ≠ f w) ∧
      ∀ i, Nat.card {v : Fin m // f v = i} = d i}

theorem profile_fiber_card {n m k : ℕ} {T : SimpleGraph (Fin n)} {U : SimpleGraph (Fin m)}
    (h : SameProfiles T U) (hk : 0 < k) (d : Fin k → ℕ) :
    Nat.card {f : Proper T (Fin k) // profile f.val = d} =
      Nat.card {f : Proper U (Fin k) // profile f.val = d} := by
  have toProfile {V : Type} (G : SimpleGraph V) :
      {f : Proper G (Fin k) // profile f.val = d} ≃
      {f : V → Fin k // (∀ v w, G.Adj v w → f v ≠ f w) ∧
        ∀ i, Nat.card {v : V // f v = i} = d i} :=
    ⟨fun f => ⟨f.val.val, f.val.property, congrFun f.property⟩,
      fun f => ⟨⟨f.val, f.property.1⟩, funext f.property.2⟩, fun _ => rfl, fun _ => rfl⟩
  rw [Nat.card_congr (toProfile T), Nat.card_congr (toProfile U)]
  exact h k hk d

theorem profile_predicate_card {n m k : ℕ} {T : SimpleGraph (Fin n)} {U : SimpleGraph (Fin m)}
    (h : SameProfiles T U) (hk : 0 < k) (P : (Fin k → ℕ) → Prop)
    (bound : ℕ) (hn : n ≤ bound) (hm : m ≤ bound) :
    Nat.card {f : Proper T (Fin k) // P (profile f.val)} =
      Nat.card {f : Proper U (Fin k) // P (profile f.val)} := by
  classical
  let code {a : ℕ} (ha : a ≤ bound) (f : Fin a → Fin k) (i : Fin k) : Fin (bound + 1) :=
    ⟨profile f i, Nat.lt_succ_of_le ((Nat.card_le_card_of_injective _ Subtype.val_injective).trans (by simpa using ha))⟩
  let valid (d : Fin k → Fin (bound + 1)) := P (fun i => (d i).val)
  have decompose {a : ℕ} (ha : a ≤ bound) (G : SimpleGraph (Fin a)) :
      Nat.card {f : Proper G (Fin k) // P (profile f.val)} =
        ∑ d : Subtype valid, Nat.card {f : Proper G (Fin k) // profile f.val = fun i => (d.val i).val} := by
    let eqv := Equiv.sigmaSubtypeFiberEquivSubtype
      (fun f : Proper G (Fin k) => code ha f.val) (q := valid) (p := fun f => P (profile f.val))
      (fun _ => Iff.rfl)
    rw [← Nat.card_congr eqv, Nat.card_sigma]
    apply Finset.sum_congr rfl
    intro d _
    apply Nat.card_congr
    apply Equiv.subtypeEquivRight
    intro f
    constructor
    · intro he
      funext i
      exact congrArg (fun x => (x i).val) he
    · intro he
      funext i
      exact Fin.ext (congrFun he i)
  rw [decompose hn T, decompose hm U]
  exact Finset.sum_congr rfl fun d _ => profile_fiber_card h hk (fun i => (d.val i).val)

theorem palette_size {V C : Type} [Fintype V] [Fintype C]
    (f : V → C) (s : C → Prop) [DecidablePred s] :
    Nat.card {v : V // s (f v)} = ∑ i : Subtype s, profile f i.val := by
  rw [← Nat.card_congr (Equiv.sigmaSubtypeFiberEquivSubtype f (q := s) (fun _ => Iff.rfl)),
    Nat.card_sigma]
  rfl

theorem same_order {n m : ℕ} {T : SimpleGraph (Fin n)} {U : SimpleGraph (Fin m)}
    (h : SameProfiles T U) (hn : 0 < n) : n = m := by
  classical
  let f : Proper T (Fin n) := ⟨id, fun _ _ hadj => hadj.ne⟩
  let d := profile f.val
  have hpos : 0 < Nat.card {g : Proper T (Fin n) // profile g.val = d} := by
    let _ : Nonempty {g : Proper T (Fin n) // profile g.val = d} := ⟨⟨f, rfl⟩⟩
    exact Nat.card_pos
  rw [profile_fiber_card h hn d] at hpos
  obtain ⟨g⟩ := (Nat.card_ne_zero.mp hpos.ne').1
  have size {a : ℕ} (c : Fin a → Fin n) : (∑ i, profile c i) = a := by
    unfold profile
    rw [← Nat.card_sigma, Nat.card_congr (Equiv.sigmaFiberEquiv c)]
    simp
  rw [← size f.val, ← size g.val.val, g.property]

end SpiderRecovery
