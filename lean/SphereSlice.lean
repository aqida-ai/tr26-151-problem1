import Sphere
namespace SphereRate
open scoped BigOperators
noncomputable section

/-- Latitude embedding of the sign cube used with the even Hamming slice.
    Each sign vector has squared length d; the statement works on that full sphere. -/
theorem sign_slice {d : ℕ} {ℓ δ : ℝ} (hl : ℓ < (d:ℝ)) (hδ : δ < 1)
    (hfit : ℓ ≤ (d:ℝ)*δ) :
    ∃ z : (Fin d → ℝ) → Fin (d+1) → ℝ,
      (∀ x, dot x x=d → dot (z x) (z x)=1) ∧
      (∀ x y, dot x y=ℓ → dot (z x) (z y)=δ) := by
  let A := (1-δ)/((d:ℝ)-ℓ)
  let B := ((d:ℝ)*δ-ℓ)/((d:ℝ)-ℓ)
  have hp : 0 < (d:ℝ)-ℓ := sub_pos.mpr hl
  have ha : 0≤A := div_nonneg (sub_nonneg.mpr hδ.le) hp.le
  have hb : 0≤B := div_nonneg (sub_nonneg.mpr hfit) hp.le
  let z (x : Fin d → ℝ) : Fin (d+1) → ℝ := Fin.cons (√B) (fun i => √A*x i)
  have repr (x y) : dot (z x) (z y)=B+A*dot x y := by
    unfold dot z
    rw [Fin.sum_univ_succ,Finset.mul_sum]
    simp only [Fin.cons_zero,Fin.cons_succ]
    have scaled (a b : ℝ) : (√A*a)*(√A*b) = A*(a*b) := by
      nlinarith only [congrArg (fun t : ℝ => t*(a*b)) (Real.sq_sqrt ha)]
    simp_rw [scaled]
    nlinarith only [Real.sq_sqrt hb]
  refine ⟨z,?_,?_⟩
  · intro x h; rw [repr,h]; unfold A B; field_simp; ring
  · intro x y h; rw [repr,h]; unfold A B; field_simp; ring

end
end SphereRate
#print axioms SphereRate.sign_slice
