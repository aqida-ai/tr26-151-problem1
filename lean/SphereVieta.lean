import Sphere
import Mathlib.RingTheory.Polynomial.Vieta
namespace SphereRate
open Polynomial Multiset
noncomputable section

lemma first_coeff (b : ℕ) : ∀ k, (monicG b (k+1)).coeff k = 0
  | 0 => by simp [monicG]
  | k+1 => by
    change (X*monicG b (k+1) - C (jacobiSq b (k+1)) * monicG b k).coeff (k+1) = _
    rw [coeff_sub,coeff_X_mul,coeff_C_mul,first_coeff b k,
      coeff_eq_zero_of_natDegree_lt (by rw [(leading b k).2]; omega)]
    ring

lemma es_one (s : Multiset ℝ) : s.esymm 1 = s.sum := by
  simp [Multiset.esymm, Multiset.powersetCard_one]

lemma es_two (s : Multiset ℝ) : s.sum^2 = (s.map (fun x => x^2)).sum + 2*s.esymm 2 := by
  induction s using Multiset.induction_on with
  | empty => simp [Multiset.esymm]
  | cons a s ih =>
    have step : (a ::ₘ s).esymm 2 = s.esymm 2 + a*s.sum := by
      simp [Multiset.esymm, Multiset.powersetCard_cons, Multiset.powersetCard_one]
      simpa using (Multiset.sum_map_mul_left (s:=s) (f:=id) (a:=a))
    rw [step,Multiset.sum_cons,Multiset.map_cons,Multiset.sum_cons]
    nlinarith only [ih]

/-- The full Vieta second-moment formula, conditional only on real splitting. -/
theorem root_square_sum {b : ℕ} (hb : 4 ≤ b) (k : ℕ)
    (hs : (monicG b (k+2)).Splits) :
    ((monicG b (k+2)).roots.map (fun x => x^2)).sum = 2*secondMoment b (k+2) := by
  let p := monicG b (k+2)
  have hm : p.Monic := (leading b (k+2)).1
  have hd : p.natDegree = k+2 := (leading b (k+2)).2
  have e₁ := coeff_eq_esymm_roots_of_splits hs (k:=k+1) (show k+1 ≤ p.natDegree by omega)
  have e₂ := coeff_eq_esymm_roots_of_splits hs (k:=k) (show k ≤ p.natDegree by omega)
  change p.coeff (k+1) = _ at e₁
  change p.coeff k = _ at e₂
  change p.coeff (k+1) = p.leadingCoeff * _ * p.roots.esymm _ at e₁
  change p.coeff k = p.leadingCoeff * _ * p.roots.esymm _ at e₂
  simp only [show (monicG b (k+2)).natDegree = k+2 from hd, hm.leadingCoeff,
    show k+2-(k+1)=1 by omega, show k+2-k=2 by omega, one_mul, pow_one,
    es_one] at e₁ e₂
  have c₁ : p.coeff (k+1) = 0 := first_coeff b (k+1)
  have c₂ : p.coeff k = -secondMoment b (k+2) := second_coeff hb k
  have id := es_two p.roots
  change (p.roots.map (fun x => x^2)).sum = _
  have hsum : p.roots.sum=0 := by linarith
  rw [hsum] at id
  nlinarith only [id,e₂,c₂]

theorem vieta_bound {b : ℕ} (hb : 4 ≤ b) (k : ℕ) (hs : (monicG b (k+2)).Splits)
    (s : ℝ) (hbound : ∀ x ∈ (monicG b (k+2)).roots, x^2 ≤ s^2) :
    (((k+2:ℕ):ℝ)-1)/((b:ℝ)+2*(k+2:ℕ)-4) ≤ s^2 := by
  let R := (monicG b (k+2)).roots
  have count : R.card = k+2 := (Polynomial.splits_iff_card_roots.mp hs).trans (leading b (k+2)).2
  have sum_bound (m : Multiset ℝ) (h : ∀ x ∈ m, x^2 ≤ s^2) :
      (m.map fun x => x^2).sum ≤ (m.card:ℝ)*s^2 := by
    induction m using Multiset.induction_on with
    | empty => simp
    | cons a m ih =>
      have ha := h a (by simp)
      have hm := ih (fun x hx => h x (by simp [hx]))
      simp only [Multiset.map_cons,Multiset.sum_cons,Multiset.card_cons,Nat.cast_add,Nat.cast_one]
      linarith
  have B := sum_bound R hbound
  change ((monicG b (k+2)).roots.map _).sum ≤ (R.card:ℝ)*s^2 at B
  rw [root_square_sum hb k hs,count] at B
  have pos : (0:ℝ) < (k+2:ℕ) := by positivity
  apply (mul_le_mul_iff_right₀ pos).mp
  convert B using 1
  simp only [secondMoment, div_eq_mul_inv,mul_inv_rev]; ring

end
end SphereRate
#print axioms SphereRate.vieta_bound
