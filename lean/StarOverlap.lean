import StarIncidence

namespace StarKernel
open Finset
open scoped BigOperators
noncomputable section
variable {α : Type*} [Fintype α] [DecidableEq α]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def tailTerm (w : Triple α → E) (p : Triple α) (a b x : α) : E :=
  if x ∈ p.val then 0 else atSet w {a,b,x}

lemma tail_sum (w : Triple α → E) (p : Triple α) {a b c : α}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hp : p.val = {a,b,c}) :
    pairSum w a b = w p + ∑ x, tailTerm w p a b x := by
  classical
  rw [pair_param w hab]
  have term (x : α) : atSet w {a,b,x} =
      (if c = x then w p else 0) + tailTerm w p a b x := by
    unfold tailTerm
    by_cases hx : x ∈ p.val
    · simp only [hx, if_true, add_zero]
      rw [hp] at hx
      simp only [mem_insert,mem_singleton] at hx
      rcases hx with rfl|rfl|rfl
      · simp [atSet,hab,hab.symm,hac.symm]
      · simp [atSet,hab,hbc.symm]
      · simp [← hp,atSet,p.property]
    · have hcx : c ≠ x := fun h => hx (by rw [←h,hp]; simp)
      simp [hx,hcx]
  simp_rw [term]; rw [Finset.sum_add_distrib]; simp

lemma tail_energy (w : Triple α → E) (p : Triple α) {a b c : α}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hp : p.val = {a,b,c}) :
    pairSum (fun q => ‖w q‖^2) a b = ‖w p‖^2 + ∑ x, ‖tailTerm w p a b x‖^2 := by
  classical
  have f (s : Finset α) : atSet (fun q => ‖w q‖^2) s = ‖atSet w s‖^2 := by unfold atSet; split_ifs <;> simp
  rw [pair_param _ hab]
  have term (x : α) : atSet (fun q => ‖w q‖^2) {a,b,x} =
      (if c = x then ‖w p‖^2 else 0) + ‖tailTerm w p a b x‖^2 := by
    rw [f]
    unfold tailTerm
    by_cases hx : x ∈ p.val
    · simp [hx]
      rw [hp] at hx
      simp only [mem_insert,mem_singleton] at hx
      rcases hx with rfl|rfl|rfl
      · simp [atSet,hab,hab.symm,hac.symm]
      · simp [atSet,hab,hbc.symm]
      · simp [← hp,atSet,p.property]
    · have hcx : c ≠ x := fun h => hx (by rw [←h,hp]; simp)
      simp [hx,hcx]
  simp_rw [term]; rw [Finset.sum_add_distrib]; simp

lemma tails_orth (w : Triple α → E) (orth : ∀ p q, Edge p q → inner ℝ (w p) (w q) = 0)
    (p : Triple α) {a b c : α} (hp : p.val = {a,b,c})
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) {x y : α} (hne : x ≠ y) :
    inner ℝ (tailTerm w p a b x) (tailTerm w p a c y) = 0 := by
  classical
  unfold tailTerm
  by_cases hx : x ∈ p.val <;> by_cases hy : y ∈ p.val <;> simp [hx,hy]
  unfold atSet
  split_ifs <;> try simp
  apply orth
  unfold Edge
  have h : ({a,b,x} : Finset α) ∩ {a,c,y} = {a} := by
    rw [hp] at hx hy
    ext z; simp at hx hy ⊢; grind
  exact h ▸ (by simp)

lemma cross_bound (w : Triple α → E) (orth : ∀ p q, Edge p q → inner ℝ (w p) (w q) = 0)
    (ker : ∀ a, point w a = 0) (p : Triple α) {a b c : α} (hp : p.val = {a,b,c})
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    2 * inner ℝ (pairSum w a b) (pairSum w a c) ≤
      pairSum (fun q => ‖w q‖^2) a b + pairSum (fun q => ‖w q‖^2) a c - 2*‖w p‖^2 := by
  classical
  have hp' : p.val = {a,c,b} := hp.trans (by ext; simp; tauto)
  have h1 := half_at w orth ker p hab (by rw [hp];simp) (by rw [hp];simp)
  have h2 := half_at w orth ker p hac (by rw [hp];simp) (by rw [hp];simp)
  have hi : inner ℝ (pairSum w a b) (pairSum w a c) =
      inner ℝ (pairSum w a b - w p) (pairSum w a c - w p) := by
    rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_self_eq_norm_sq,
        ←real_inner_comm (pairSum w a b) (w p)]
    linarith
  have sub1 : pairSum w a b - w p = ∑ x, tailTerm w p a b x := by rw [tail_sum w p hab hac hbc hp]; abel
  have sub2 : pairSum w a c - w p = ∑ x, tailTerm w p a c x := by rw [tail_sum w p hac hab hbc.symm hp']; abel
  rw [hi,sub1,sub2,sum_inner]
  have diagonal (x : α) : inner ℝ (tailTerm w p a b x) (∑ y, tailTerm w p a c y) =
      inner ℝ (tailTerm w p a b x) (tailTerm w p a c x) := by
    rw [inner_sum]
    exact Finset.sum_eq_single x (fun y _ hy => tails_orth w orth p hp hab hac hbc hy.symm)
      (by simp)
  simp_rw [diagonal]
  rw [Finset.mul_sum,tail_energy w p hab hac hbc hp,tail_energy w p hac hab hbc.symm hp']
  have hle := Finset.sum_le_sum (s:=Finset.univ) (fun x _ =>
    show 2*inner ℝ (tailTerm w p a b x) (tailTerm w p a c x) ≤
      ‖tailTerm w p a b x‖^2 + ‖tailTerm w p a c x‖^2 from by
        have h := sq_nonneg ‖tailTerm w p a b x - tailTerm w p a c x‖
        rw [norm_sub_sq_real] at h
        linarith)
  rw [Finset.sum_add_distrib] at hle
  linarith

lemma energy_count (w : Triple α → E) (p : Triple α) {a b c : α} (hp : p.val = {a,b,c}) :
    pairSum (fun q => ‖w q‖^2) a b + pairSum (fun q => ‖w q‖^2) a c +
    pairSum (fun q => ‖w q‖^2) b c ≤ (∑ q, ‖w q‖^2) + 2*‖w p‖^2 := by
  classical
  have hex : 2*‖w p‖^2 = ∑ q : Triple α, if p = q then 2*‖w q‖^2 else 0 := by simp
  rw [hex]
  unfold pairSum collect
  rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro q _
  by_cases he : p = q
  · subst q; simp [hp]; linarith
  have hh : ¬ (a ∈ q.val ∧ b ∈ q.val ∧ c ∈ q.val) := by
    rintro ⟨ha,hb,hc⟩
    apply he
    apply Subtype.ext
    apply Finset.eq_of_subset_of_card_le
    · rw [hp]; intro x hx; simp only [mem_insert,mem_singleton] at hx; rcases hx with rfl|rfl|rfl <;> assumption
    · simp [p.property,q.property]
  by_cases ha : a ∈ q.val <;> by_cases hb : b ∈ q.val <;> by_cases hc : c ∈ q.val <;>
    simp_all [sq_nonneg]

lemma pointwise (w : Triple α → E) (orth : ∀ p q, Edge p q → inner ℝ (w p) (w q) = 0)
    (ker : ∀ a, point w a = 0) (p : Triple α) : 13*‖w p‖^2 ≤ 10*∑ q, ‖w q‖^2 := by
  classical
  obtain ⟨a,b,c,hab,hac,hbc,hp⟩ := Finset.card_eq_three.mp p.property
  have hb : p.val = {b,a,c} := hp.trans (by ext; simp; tauto)
  have hc : p.val = {c,a,b} := hp.trans (by ext; simp; tauto)
  have c1 := cross_bound w orth ker p hp hab hac hbc
  have c2 := cross_bound w orth ker p hb hab.symm hbc hac
  have c3 := cross_bound w orth ker p hc hac.symm hbc.symm hab
  rw [pair_comm w b a,pair_comm (fun q => ‖w q‖^2) b a] at c2
  rw [pair_comm w c a,pair_comm w c b,pair_comm (fun q => ‖w q‖^2) c a,
    pair_comm (fun q => ‖w q‖^2) c b] at c3
  have e1 := pair_energy w orth ker hab
  have e2 := pair_energy w orth ker hac
  have e3 := pair_energy w orth ker hbc
  have h1 := half_at w orth ker p hab (by rw [hp];simp) (by rw [hp];simp)
  have h2 := half_at w orth ker p hac (by rw [hp];simp) (by rw [hp];simp)
  have h3 := half_at w orth ker p hbc (by rw [hp];simp) (by rw [hp];simp)
  have cnt := energy_count w p hp
  have h := sq_nonneg ‖(pairSum w a b + pairSum w a c + pairSum w b c) - (3/2:ℝ) • w p‖
  rw [norm_sub_sq_real, norm_add_sq_real, norm_add_sq_real, inner_add_left,
    real_inner_smul_right,inner_add_left, inner_add_left, norm_smul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 3/2),
    ←real_inner_comm (pairSum w a b) (w p), ←real_inner_comm (pairSum w a c) (w p),
    ←real_inner_comm (pairSum w b c) (w p)] at h
  nlinarith only [h,c1,c2,c3,e1,e2,e3,h1,h2,h3,cnt]

end
end StarKernel
