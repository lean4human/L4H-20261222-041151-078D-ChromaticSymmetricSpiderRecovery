import Mathlib
import ProfileCounts

open SimpleGraph

open SpiderRecovery

namespace SpiderPartitions

def leftSide {V C D : Type} {G : SimpleGraph V} (f : Proper G (C ⊕ D)) : Set V :=
  {v | (f.val v).isLeft}

noncomputable def paletteSplit {V C D : Type} (G : SimpleGraph V) (s : Set V) :
    {f : Proper G (C ⊕ D) // leftSide f = s} ≃
      Proper (G.induce s) C × Proper (G.induce sᶜ) D := by
  classical
  let left (f : {f : Proper G (C ⊕ D) // leftSide f = s}) (v : s) :
      (f.val.val v.val).isLeft := by
    change v.val ∈ leftSide f.val
    rw [f.property]
    exact v.property
  let right (f : {f : Proper G (C ⊕ D) // leftSide f = s}) (v : ↥sᶜ) :
      (f.val.val v.val).isRight := by
    have hv : v.val ∉ leftSide f.val := by
      rw [f.property]
      exact v.property
    change ¬(f.val.val v.val).isLeft = true at hv
    generalize f.val.val v.val = c at *
    cases c <;> simp_all
  have leftEval (f : {f : Proper G (C ⊕ D) // leftSide f = s}) (v : s) :
      Sum.inl ((f.val.val v.val).getLeft (left f v)) = f.val.val v.val := by
    generalize left f v = h
    generalize f.val.val v.val = c at *
    cases c with
    | inl => rfl
    | inr => cases h
  have rightEval (f : {f : Proper G (C ⊕ D) // leftSide f = s}) (v : ↥sᶜ) :
      Sum.inr ((f.val.val v.val).getRight (right f v)) = f.val.val v.val := by
    generalize right f v = h
    generalize f.val.val v.val = c at *
    cases c with
    | inl => cases h
    | inr => rfl
  let split (f : {f : Proper G (C ⊕ D) // leftSide f = s}) :
      Proper (G.induce s) C × Proper (G.induce sᶜ) D :=
    (⟨fun v => (f.val.val v.val).getLeft (left f v), fun x y h eq => by
      apply f.val.property x.val y.val h
      exact (leftEval f x).symm.trans ((congrArg Sum.inl eq).trans (leftEval f y))⟩,
     ⟨fun v => (f.val.val v.val).getRight (right f v), fun x y h eq => by
      apply f.val.property x.val y.val h
      exact (rightEval f x).symm.trans ((congrArg Sum.inr eq).trans (rightEval f y))⟩)
  let joinFun (p : Proper (G.induce s) C × Proper (G.induce sᶜ) D) (v : V) : C ⊕ D :=
    if h : v ∈ s then Sum.inl (p.1.val ⟨v, h⟩) else Sum.inr (p.2.val ⟨v, h⟩)
  have properJoin (p : Proper (G.induce s) C × Proper (G.induce sᶜ) D) :
      ∀ v w, G.Adj v w → joinFun p v ≠ joinFun p w := by
    intro v w hvw
    by_cases hv : v ∈ s <;> by_cases hw : w ∈ s
    · simpa [joinFun, hv, hw] using p.1.property ⟨v, hv⟩ ⟨w, hw⟩ hvw
    · simp [joinFun, hv, hw]
    · simp [joinFun, hv, hw]
    · simpa [joinFun, hv, hw] using p.2.property ⟨v, hv⟩ ⟨w, hw⟩ hvw
  let join (p : Proper (G.induce s) C × Proper (G.induce sᶜ) D) :
      {f : Proper G (C ⊕ D) // leftSide f = s} :=
    ⟨⟨joinFun p, properJoin p⟩, by
      ext v
      by_cases hv : v ∈ s <;> simp [leftSide, joinFun, hv]⟩
  refine ⟨split, join, ?_, ?_⟩
  · intro f
    apply Subtype.ext
    apply Subtype.ext
    funext v
    change joinFun (split f) v = f.val.val v
    by_cases hv : v ∈ s
    · simp only [joinFun, dite_eq_left hv]
      exact leftEval f ⟨v, hv⟩
    · simp only [joinFun, dite_eq_right hv]
      exact rightEval f ⟨v, hv⟩
  · intro p
    apply Prod.ext <;> apply Subtype.ext <;> funext v
    · have hv : v.val ∈ s := v.property
      apply Sum.inl_injective (β := D)
      exact (leftEval (join p) v).trans (by simp [join, joinFun, hv])
    · have hv : v.val ∉ s := v.property
      apply Sum.inr_injective (α := C)
      exact (rightEval (join p) v).trans (by simp [join, joinFun, hv])

end SpiderPartitions
