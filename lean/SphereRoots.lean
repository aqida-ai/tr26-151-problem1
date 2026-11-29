import SphereVieta
import Mathlib.Analysis.Complex.Polynomial.Basic
namespace SphereRate
open Polynomial Finset
noncomputable section

lemma jacobi_bounds {b : ℕ} (hb : 4≤b) (j : ℕ) :
    0 ≤ jacobiSq b (j+1) ∧ 4*jacobiSq b (j+1) ≤ 1 := by
  have B : (4:ℝ)≤b := by exact_mod_cast hb
  have J : (0:ℝ)≤j := Nat.cast_nonneg _
  unfold jacobiSq
  push_cast
  have h₁ : 0 < 2*((j:ℝ)+1)+b-4 := by linarith
  have h₂ : 0 < 2*((j:ℝ)+1)+b-2 := by linarith
  constructor
  · apply div_nonneg _ (mul_nonneg h₁.le h₂.le)
    apply mul_nonneg <;> linarith
  · rw [←mul_div_assoc,div_le_one (mul_pos h₁ h₂)]
    nlinarith only [mul_nonneg (sub_nonneg.mpr B) (show 0 ≤ (b:ℝ)-2 by linarith)]

def complexEval (b d : ℕ) (z : ℂ) := ((monicG b d).map Complex.ofRealHom).eval z

lemma eval_step (b j : ℕ) (z : ℂ) :
    complexEval b (j+2) z = z*complexEval b (j+1) z - (jacobiSq b (j+1):ℂ)*complexEval b j z := by
  simp [complexEval,monicG]

/-- Every ratio of consecutive polynomials preserves the sign of the imaginary part. -/
lemma no_nonreal {b : ℕ} (hb : 4≤b) {z : ℂ} (hz : z.im≠0) :
    ∀ d, complexEval b d z ≠ 0 ∧ 0 < (complexEval b (d+1) z / complexEval b d z).im*z.im
  | 0 => by simp [complexEval,monicG]; exact hz
  | j+1 => by
    obtain ⟨h₀,hI⟩ := no_nonreal hb hz j
    let R := complexEval b (j+1) z / complexEval b j z
    have hr : R≠0 := by intro h; change 0 < R.im*z.im at hI; simp [h] at hI
    have h₁ : complexEval b (j+1) z ≠ 0 := by intro h; apply hr; simp [R,h]
    refine ⟨h₁,?_⟩
    have he : complexEval b (j+2) z / complexEval b (j+1) z = z - (jacobiSq b (j+1):ℂ)/R := by
      rw [eval_step]; dsimp [R]; field_simp
    rw [he]
    have hi : (z-(jacobiSq b (j+1):ℂ)/R).im*z.im = z.im^2 +
        jacobiSq b (j+1) * (R.im*z.im) / Complex.normSq R := by
      simp [Complex.div_im]; ring
    rw [hi]
    exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hz)
      (div_nonneg (mul_nonneg (jacobi_bounds hb j).1 hI.le) (Complex.normSq_nonneg _))

theorem real_splits {b : ℕ} (hb : 4≤b) (d : ℕ) : (monicG b d).Splits := by
  apply Polynomial.Splits.of_splits_map Complex.ofRealHom (IsAlgClosed.splits _)
  intro z hz
  have hroot := Polynomial.isRoot_of_mem_roots hz
  have h0 : complexEval b d z = 0 := hroot
  have him : z.im = 0 := by by_contra h; exact (no_nonreal hb h d).1 h0
  exact ⟨z.re,Complex.ext (by simp) (by simp [him])⟩

lemma parity (b : ℕ) (x : ℝ) : ∀ d, (monicG b d).eval (-x) = (-1)^d*(monicG b d).eval x
  | 0 => by simp [monicG]
  | 1 => by simp [monicG]
  | j+2 => by
    change (X*monicG b (j+1)-C (jacobiSq b (j+1))*monicG b j).eval _ = _*
      (X*monicG b (j+1)-C (jacobiSq b (j+1))*monicG b j).eval _
    simp only [eval_sub,eval_mul,eval_X,eval_C,parity b x (j+1),parity b x j,pow_succ]
    ring

lemma above_one {b : ℕ} (hb : 4≤b) {x : ℝ} (hx : 1≤x) :
    ∀ j, 0 < (monicG b j).eval x ∧ (monicG b j).eval x < 2*(monicG b (j+1)).eval x
  | 0 => by simp [monicG]; linarith
  | j+1 => by
    obtain ⟨h₀,h₁⟩ := above_one hb hx j
    have ha := (jacobi_bounds hb j).2
    have hn : 0 < (monicG b (j+1)).eval x := by linarith
    refine ⟨hn,?_⟩
    change _ < 2*((X*monicG b (j+1)-C (jacobiSq b (j+1))*monicG b j).eval x)
    simp only [eval_sub,eval_mul,eval_X,eval_C]
    nlinarith only [h₁,mul_le_mul_of_nonneg_right ha h₀.le,mul_le_mul_of_nonneg_right hx hn.le]

/-- Unconditional real zero in [0,1) satisfying the Vieta estimate. -/
theorem largest_zero {b : ℕ} (hb : 4≤b) (k : ℕ) :
    ∃ s : ℝ, 0≤s ∧ s<1 ∧ (monicG b (k+2)).eval s=0 ∧
        (((k+2:ℕ):ℝ)-1)/((b:ℝ)+2*(k+2:ℕ)-4) ≤ s^2 := by
  let p := monicG b (k+2)
  have nz : p≠0 := (leading b (k+2)).1.ne_zero
  have sp := real_splits hb (k+2)
  have card : p.roots.card = k+2 := (Polynomial.splits_iff_card_roots.mp sp).trans (leading b _).2
  have ne : p.roots.toFinset.Nonempty := by
    by_contra! h; have he : p.roots = 0 := Multiset.toFinset_eq_empty.mp h
    rw [he] at card; simp at card
  let s := p.roots.toFinset.max' ne
  have hs : s ∈ p.roots := Multiset.mem_toFinset.mp (Finset.max'_mem _ ne)
  have heval : p.eval s=0 := Polynomial.isRoot_of_mem_roots hs
  have upper (x) (h : x ∈ p.roots) : x≤s := Finset.le_max' _ _ (Multiset.mem_toFinset.mpr h)
  have opposite (x) (h : x ∈ p.roots) : -x ∈ p.roots := by
    apply (Polynomial.mem_roots nz).mpr
    change (monicG b (k+2)).eval (-x) = 0
    rw [parity,show (monicG b (k+2)).eval x=0 from Polynomial.isRoot_of_mem_roots h,mul_zero]
  have hspos : 0 ≤ s := by have := upper (-s) (opposite s hs); linarith
  refine ⟨s,hspos,?_,heval,vieta_bound hb k sp s ?_⟩
  · by_contra! h; exact (above_one hb h (k+2)).1.ne' heval
  · intro x hx
    nlinarith only [mul_nonneg (sub_nonneg.mpr (upper x hx)) (show 0≤s+x by linarith [upper (-x) (opposite x hx)])]


/-- The concrete ceiling degree in the elementary proof works for every b ≥ 4. -/
def budget (b : ℕ) (δ : ℝ) := ⌈(b:ℝ)*δ^2/(1-2*δ^2)⌉₊ + 2

theorem budget_root {b : ℕ} (hb : 4≤b) {δ : ℝ} (hd : 0≤δ) (hsmall : 2*δ^2 < 1) :
    ∃ s : ℝ, δ≤s ∧ s<1 ∧ (monicG b (budget b δ)).eval s=0 := by
  let k := ⌈(b:ℝ)*δ^2/(1-2*δ^2)⌉₊
  obtain ⟨s,h₀,h₁,hr,hbnd⟩ := largest_zero hb k
  refine ⟨s,?_,h₁,hr⟩
  have hpos : 0 < 1-2*δ^2 := by linarith
  have hk : (b:ℝ)*δ^2 ≤ (k:ℝ)*(1-2*δ^2) := (div_le_iff₀ hpos).mp (Nat.le_ceil _)
  have hden : 0 < (b:ℝ)+2*k := by
    have B : (4:ℝ)≤b := by exact_mod_cast hb
    linarith [Nat.cast_nonneg (α:=ℝ) k]
  have hrat : (δ:ℝ)^2 ≤ ((k:ℝ)+1)/((b:ℝ)+2*k) := by
    apply (le_div_iff₀ hden).2
    nlinarith only [hk]
  push_cast at hbnd
  ring_nf at hbnd hrat
  nlinarith only [hbnd,hrat,h₀,hd]

def harmonicSize (b d : ℕ) := (b+d-1).choose d - (b+d-3).choose (d-2)

theorem finite_sphere_bound {n : ℕ} (hn : 3≤n) {δ : ℝ} (hd : 0≤δ) (hsmall : 2*δ^2<1)
    (Y : (Fin (n+1) → ℝ) → Fin (harmonicSize (n+1) (budget (n+1) δ)) → ℝ)
    (addition : ∀ z w, dot z z=1 → dot w w=1 → dot (Y z) (Y w) =
       (monicG (n+1) (budget (n+1) δ)).eval (dot z w) /
       (monicG (n+1) (budget (n+1) δ)).eval 1) :
    ∃ f : (Fin n → ℝ) → Fin (harmonicSize (n+1) (budget (n+1) δ)) → ℝ,
      (∀ x, dot x x=1 → dot (f x) (f x)=1) ∧
      (∀ x y, dot x x=1 → dot y y=1 → dot x y=δ → dot (f x) (f y)=0) := by
  have hb : 4≤n+1 := by omega
  obtain ⟨s,hs,hs',hr⟩ := budget_root hb hd hsmall
  have hp := (above_one hb (le_refl (1:ℝ)) (budget (n+1) δ)).1
  exact orthogonalize (lt_of_le_of_lt hs hs') hs hs'.le
    (fun t => (monicG (n+1) (budget (n+1) δ)).eval t /
      (monicG (n+1) (budget (n+1) δ)).eval 1) (div_self hp.ne') (by simp [hr]) Y addition

end
end SphereRate
#print axioms SphereRate.real_splits
#print axioms SphereRate.largest_zero
#print axioms SphereRate.finite_sphere_bound
