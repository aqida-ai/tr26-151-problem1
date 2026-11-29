import ProjectiveLimit
namespace TripleCost
open Finset Filter
open scoped Topology BigOperators
noncomputable section

def cdot {d : ℕ} (x y : Fin d → ℂ) := ∑ a, (starRingEnd ℂ) (x a) * y a
def ComplexRep (n D r : ℕ) := ∃ u : T (Fin n) → Fin r → Fin D → ℂ,
    (∀ p i j, cdot (u p i) (u p j) = if i=j then 1 else 0) ∧
    (∀ p q, (p.val ∩ q.val).card=1 → ∀ i j, cdot (u p i) (u q j)=0)

lemma complex_of_real {n D r : ℕ} (h : Rep n D r) : ComplexRep n D r := by
  obtain ⟨u,on,ort⟩ := h
  have castDot (x y : Fin D → ℝ) : cdot (fun a => (x a : ℂ)) (fun a => (y a : ℂ)) =
      (dot x y : ℂ) := by simp [cdot,dot,Complex.ofReal_sum]
  refine ⟨fun p i a => (u p i a : ℂ),?_,?_⟩
  · intro p i j; rw [castDot,on]; split_ifs <;> norm_num
  · intro p q h i j; rw [castDot,ort p q h]; norm_num

def rail (b c : Bool) (z : ℂ) : ℝ :=
  if b then (if c then z.re else -z.im) else (if c then z.im else z.re)

lemma rail_dot {D : ℕ} (b c : Bool) (x y : Fin D → ℂ) :
    dot (fun a : Fin D × Bool => rail b a.2 (x a.1))
        (fun a : Fin D × Bool => rail c a.2 (y a.1)) =
      if b=c then (cdot x y).re else if b then (cdot x y).im else -(cdot x y).im := by
  unfold dot cdot
  rw [Fintype.sum_prod_type]
  cases b <;> cases c <;>
    simp only [Fintype.sum_bool,rail,Bool.false_eq_true,if_false,if_true,if_pos rfl,
      Bool.true_eq_false,Complex.re_sum,Complex.im_sum,Complex.mul_re,Complex.mul_im,
      Complex.conj_re,Complex.conj_im,←Finset.sum_neg_distrib] <;>
    apply Finset.sum_congr rfl <;> intro a _ <;> ring

lemma real_of_complex {n D r : ℕ} (h : ComplexRep n D r) : Rep n (2*D) (2*r) := by
  classical
  obtain ⟨u,on,ort⟩ := h
  let I : Fin (2*r) ≃ (Fin r × Bool) := Fintype.equivOfCardEq (by simp [mul_comm])
  let A : Fin (2*D) ≃ (Fin D × Bool) := Fintype.equivOfCardEq (by simp [mul_comm])
  let w p (i : Fin r × Bool) (a : Fin D × Bool) := rail i.2 a.2 (u p i.1 a.1)
  refine ⟨fun p i a => w p (I i) (A a),?_,?_⟩
  · intro p i j
    rw [dot_reindex]; unfold w; rw [rail_dot,on]
    by_cases h1 : (I i).1=(I j).1 <;> by_cases h2 : (I i).2=(I j).2
    · have he := I.injective (Prod.ext h1 h2)
      simp [h1,h2,he]
    · have he : i≠j := fun e => h2 (e ▸ rfl)
      simp [h1,h2,he]
    · have he : i≠j := fun e => h1 (e ▸ rfl)
      simp [h1,h2,he]
    · have he : i≠j := fun e => h1 (e ▸ rfl)
      simp [h1,h2,he]
  · intro p q he i j
    rw [dot_reindex]; unfold w; rw [rail_dot,ort p q he]
    simp

def costs (n : ℕ) : Set ℝ := {x | ∃ D r : ℕ, 0<r ∧ ComplexRep n D r ∧ x=(D:ℝ)/r}
def projectiveRank (n : ℕ) := sInf (costs n)

lemma eq_normalized {n : ℕ} (hn : 3 ≤ n) : normalizedRank n = projectiveRank n / weight n := by
  have hp := wt_pos hn
  have bn : BddBelow (costs n) := by
    refine ⟨0,?_⟩; rintro _ ⟨D,r,_,_,rfl⟩; positivity
  have ne : (costs n).Nonempty := ⟨_,_,1,by decide,complex_of_real (basis_rep n),rfl⟩
  have vn : (values n).Nonempty := ⟨_,_,1,by decide,basis_rep n,rfl⟩
  apply le_antisymm
  · apply (le_div_iff₀ hp).2
    apply le_csInf ne
    rintro _ ⟨D,r,hr,h,rfl⟩
    have A : normCost n (2*D) (2*r) ∈ values n :=
      ⟨_,_,by omega,real_of_complex h,rfl⟩
    have B := csInf_le (value_bdd n) A
    change normalizedRank n ≤ _ at B
    have he : normCost n (2*D) (2*r) = ((D:ℝ)/r)/weight n := by
      unfold normCost; push_cast; field_simp (disch:=positivity)
    rw [he] at B
    exact (le_div_iff₀ hp).1 B
  · apply le_csInf vn
    rintro _ ⟨D,r,hr,h,rfl⟩
    have H := csInf_le bn (show (D:ℝ)/r ∈ costs n from ⟨_,_,hr,complex_of_real h,rfl⟩)
    unfold normCost
    rw [← div_div]
    exact div_le_div_of_nonneg_right H hp.le

theorem projective_rank_limit :
    Tendsto (fun n => projectiveRank n / weight n) atTop (𝓝 c_f) ∧
      1/26 ≤ c_f ∧ c_f ≤ 1/7 := by
  refine ⟨tendsto_normalized.congr' ?_,constant_interval⟩
  filter_upwards [eventually_ge_atTop 3] with n hn using eq_normalized hn

theorem finite_normalized {n s : ℕ} (hs : 3≤s) (hn : s≤n) :
    normalizedRank n ≤ normalizedRank s * ((n:ℝ)/((s:ℝ)*(n/s:ℕ))) := by
  have ns : 0<n := by omega
  have ss : 0<s := by omega
  have qs := Nat.div_pos hn ss
  let A := (n:ℝ)/((s:ℝ)*(n/s:ℕ))
  have apos : 0<A := by dsimp [A]; positivity
  apply (div_le_iff₀ apos).1
  have vn : (values s).Nonempty := ⟨_,_,1,by decide,basis_rep s,rfl⟩
  apply le_csInf vn
  rintro _ ⟨D,r,hr,R,rfl⟩
  exact (div_le_iff₀ apos).2 (packed_bound hs hn hr R)

theorem finite_projective_bound {n s : ℕ} (hs : 3≤s) (hn : s≤n) :
    projectiveRank n ≤ (n.choose 3:ℝ) / ((n/s:ℕ)*(s.choose 3:ℝ)) * projectiveRank s := by
  have H := finite_normalized hs hn
  rw [eq_normalized (by omega),eq_normalized hs] at H
  have ws := wt_pos hs
  have wn := wt_pos (n:=n) (by omega)
  have qs : 0<n/s := Nat.div_pos hn (by omega)
  have ss : 0<s := by omega
  have sc := Nat.choose_pos hs
  have hc : 6*(s.choose 3:ℝ) = (s:ℝ)*weight s := choose3_real s
  have h := (div_le_iff₀ wn).mp H
  apply h.trans
  apply le_of_eq
  field_simp (disch:=positivity)
  linear_combination (projectiveRank s)*((n.choose 3:ℝ)*hc-(s.choose 3:ℝ)*choose3_real n)

theorem ten : projectiveRank 10 ≤ 80/7 := by
  have h := packed_bound (n:=10) (s:=9) (by decide) (by decide) (by decide) nine
  rw [eq_normalized (by decide)] at h
  norm_num [normCost,weight] at h
  linarith

end
end TripleCost
#print axioms TripleCost.projective_rank_limit
#print axioms TripleCost.finite_projective_bound
#print axioms TripleCost.ten
