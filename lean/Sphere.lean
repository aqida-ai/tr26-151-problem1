import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Tactic

/-! Real latitude maps and the second moment of the monic Gegenbauer recurrence. -/
namespace SphereRate
open scoped BigOperators
open Finset Polynomial
noncomputable section

def dot {n : ℕ} (x y : Fin n → ℝ) : ℝ := ∑ i, x i * y i

def lift {n : ℕ} (t : ℝ) (x : Fin n → ℝ) : Fin (n+1) → ℝ :=
  Fin.cons (Real.sqrt t) (fun i => Real.sqrt (1-t) * x i)

theorem lift_dot {n : ℕ} {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (x y : Fin n → ℝ) :
    dot (lift t x) (lift t y) = (1-t) * dot x y + t := by
  unfold dot lift
  rw [Fin.sum_univ_succ, Finset.mul_sum]
  simp only [Fin.cons_zero, Fin.cons_succ]
  have he (a b : ℝ) : (√(1-t)*a)*(√(1-t)*b) = (1-t)*(a*b) := by
    nlinarith only [congrArg (fun z : ℝ => z*(a*b)) (Real.sq_sqrt (sub_nonneg.mpr ht'))]
  simp_rw [he]
  nlinarith only [Real.sq_sqrt ht]

theorem latitude_parameters {δ s : ℝ} (hδ : δ < 1) (hs : δ ≤ s) (hs' : s ≤ 1) :
    0 ≤ (s-δ)/(1-δ) ∧ (s-δ)/(1-δ) ≤ 1 ∧
    (1-(s-δ)/(1-δ))*δ + (s-δ)/(1-δ) = s := by
  have hp : 0 < 1-δ := by linarith
  refine ⟨div_nonneg (sub_nonneg.mpr hs) hp.le, (div_le_one hp).2 (by linarith), ?_⟩
  field_simp
  ring

theorem orthogonalize {n m : ℕ} {δ s : ℝ} (hδ : δ < 1) (hs : δ ≤ s)
    (hs' : s ≤ 1) (p : ℝ → ℝ) (hp1 : p 1 = 1) (hp0 : p s = 0)
    (Y : (Fin (n+1) → ℝ) → Fin m → ℝ)
    (hY : ∀ z w, dot z z = 1 → dot w w = 1 → dot (Y z) (Y w) = p (dot z w)) :
    ∃ f : (Fin n → ℝ) → Fin m → ℝ,
      (∀ x, dot x x = 1 → dot (f x) (f x) = 1) ∧
      (∀ x y, dot x x = 1 → dot y y = 1 → dot x y = δ → dot (f x) (f y) = 0) := by
  obtain ⟨h0,h1,he⟩ := latitude_parameters hδ hs hs'
  let t := (s-δ)/(1-δ)
  have unit (x : Fin n → ℝ) (hx : dot x x = 1) : dot (lift t x) (lift t x) = 1 := by
    rw [lift_dot h0 h1, hx]; ring
  refine ⟨fun x => Y (lift t x), ?_, ?_⟩
  · intro x hx
    rw [hY _ _ (unit x hx) (unit x hx), unit x hx, hp1]
  · intro x y hx hy hxy
    rw [hY _ _ (unit x hx) (unit y hy), lift_dot h0 h1, hxy, he, hp0]

theorem nonpositive {n : ℕ} {δ : ℝ} (hδ : δ ≤ 0) :
    ∃ f : (Fin n → ℝ) → Fin (n+1) → ℝ,
      (∀ x, dot x x = 1 → dot (f x) (f x) = 1) ∧
      (∀ x y, dot x y = δ → dot (f x) (f y) = 0) := by
  obtain ⟨h0,h1,he⟩ := latitude_parameters (s := 0) (by linarith : δ < 1) hδ (by norm_num)
  refine ⟨lift ((0-δ)/(1-δ)), ?_, ?_⟩
  · intro x hx
    rw [lift_dot h0 h1, hx]; ring
  · intro x y hxy
    rw [lift_dot h0 h1, hxy, he]

def jacobiSq (b j : ℕ) : ℝ :=
  (j:ℝ)*((j:ℝ)+b-3) / ((2*(j:ℝ)+b-4)*(2*(j:ℝ)+b-2))

def secondMoment (b d : ℕ) : ℝ :=
  (d:ℝ)*((d:ℝ)-1)/(2*((b:ℝ)+2*d-4))

def monicG (b : ℕ) : ℕ → ℝ[X]
  | 0 => 1
  | 1 => X
  | n+2 => X * monicG b (n+1) - C (jacobiSq b (n+1)) * monicG b n

theorem leading (b : ℕ) : ∀ d, (monicG b d).Monic ∧ (monicG b d).natDegree = d
  | 0 => by simp [monicG]
  | 1 => by simp [monicG]
  | d+2 => by
    obtain ⟨hm,hd⟩ := leading b (d+1)
    obtain ⟨_,hd'⟩ := leading b d
    have degx : (X * monicG b (d+1)).natDegree = d+2 := by rw [natDegree_X_mul hm.ne_zero, hd]
    have hlt : (C (jacobiSq b (d+1)) * monicG b d).natDegree <
        (X * monicG b (d+1)).natDegree := by
      have h := natDegree_C_mul_le (jacobiSq b (d+1)) (monicG b d)
      omega
    exact ⟨(monic_X.mul hm).sub_of_left (degree_lt_degree (by omega : (C (jacobiSq b (d+1)) * monicG b d).natDegree < (X * monicG b (d+1)).natDegree)), (natDegree_sub_eq_left_of_natDegree_lt hlt).trans degx⟩

theorem moment_step {b : ℕ} (hb : 4 ≤ b) (d : ℕ) :
    secondMoment b (d+3) = secondMoment b (d+2) + jacobiSq b (d+2) := by
  have h : (4:ℝ) ≤ b := by exact_mod_cast hb
  unfold secondMoment jacobiSq
  push_cast
  have hd : 0 ≤ (d:ℝ) := Nat.cast_nonneg _
  field_simp (disch := first | positivity | linarith) <;> ring

theorem second_coeff {b : ℕ} (hb : 4 ≤ b) : ∀ d : ℕ,
    (monicG b (d+2)).coeff d = -secondMoment b (d+2)
  | 0 => by
    have h : (4:ℝ) ≤ b := by exact_mod_cast hb
    simp [monicG, secondMoment, jacobiSq]
    field_simp (disch := first | positivity | linarith) <;> ring
  | d+1 => by
    have hlead : (monicG b (d+1)).coeff (d+1) = 1 := by
      have h := (leading b (d+1)).1.coeff_natDegree
      rwa [(leading b (d+1)).2] at h
    change (X * monicG b (d+2) - C (jacobiSq b (d+2)) * monicG b (d+1)).coeff (d+1) = _
    rw [coeff_sub, coeff_X_mul, coeff_C_mul, hlead, second_coeff hb d, moment_step hb d]
    ring

theorem mean_square_bound {d : ℕ} {s : ℝ} (u : Fin d → ℝ) (hu : ∀ i, (u i)^2 ≤ s^2)
    {b : ℕ} (hd : 0 < d)
    (hm : ∑ i, (u i)^2 = 2 * secondMoment b d) :
    ((d:ℝ)-1)/((b:ℝ)+2*d-4) ≤ s^2 := by
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hu i)
  rw [hm] at hsum
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have hp : (0:ℝ) < d := by exact_mod_cast hd
  have he : 2 * secondMoment b d = (d:ℝ)*(((d:ℝ)-1)/((b:ℝ)+2*d-4)) := by
    simp only [secondMoment, div_eq_mul_inv, mul_inv_rev]
    ring
  rw [he] at hsum
  exact (mul_le_mul_iff_right₀ hp).mp hsum

end
end SphereRate
#print axioms SphereRate.orthogonalize
#print axioms SphereRate.nonpositive
#print axioms SphereRate.second_coeff
#print axioms SphereRate.mean_square_bound
