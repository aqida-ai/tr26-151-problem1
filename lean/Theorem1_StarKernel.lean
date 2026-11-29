import StarOverlap

namespace StarKernel
open Finset
open scoped BigOperators
noncomputable section
variable {α : Type*} [Fintype α] [DecidableEq α]
variable {r : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Point synthesis: the vector `∑ k, c (p, k) • u p k`. -/
noncomputable def syn (u : Triple α → Fin r → E) (c : Triple α × Fin r → ℝ) (p : Triple α) : E :=
  ∑ k, c (p, k) • u p k

/-- Point weight: `∑ k, c (p, k) ^ 2`. -/
noncomputable def wt (c : Triple α × Fin r → ℝ) (p : Triple α) : ℝ := ∑ k, c (p, k) ^ 2

theorem wt_nonneg (c : Triple α × Fin r → ℝ) (p : Triple α) : 0 ≤ wt c p := by
  unfold wt
  exact Finset.sum_nonneg (fun k _ => sq_nonneg _)

theorem syn_add (u : Triple α → Fin r → E) (c c' : Triple α × Fin r → ℝ) (p : Triple α) :
    syn u (c + c') p = syn u c p + syn u c' p := by
  unfold syn
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  rw [Pi.add_apply, add_smul]

theorem syn_smul (u : Triple α → Fin r → E) (a : ℝ) (c : Triple α × Fin r → ℝ) (p : Triple α) :
    syn u (a • c) p = a • syn u c p := by
  unfold syn
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [Pi.smul_apply, smul_eq_mul, mul_smul]

/-- (F1) `⟪u p l, syn p⟫ = c (p, l)` by orthonormality of `u p`. -/
theorem inner_u_syn_self (u : Triple α → Fin r → E) (h_on : ∀ p, Orthonormal ℝ (u p))
    (c : Triple α × Fin r → ℝ) (p : Triple α) (l : Fin r) :
    inner ℝ (u p l) (syn u c p) = c (p, l) := by
  unfold syn
  exact (h_on p).inner_right_fintype (fun k => c (p, k)) l

/-- (F2) `⟪u p l, syn q⟫ = 0` when `p`, `q` are adjacent. -/
theorem inner_u_syn_adj (u : Triple α → Fin r → E)
    (h_orth : ∀ p q, Edge p q → ∀ k l, inner ℝ (u p k) (u q l) = 0)
    (c : Triple α × Fin r → ℝ) {p q : Triple α} (hpq : Edge p q) (l : Fin r) :
    inner ℝ (u p l) (syn u c q) = 0 := by
  unfold syn
  rw [inner_sum]
  apply Finset.sum_eq_zero
  intro k _
  rw [inner_smul_right, h_orth p q hpq l k, mul_zero]

/-- (F3) expansion of the left factor. -/
theorem inner_syn_left (u : Triple α → Fin r → E) (c : Triple α × Fin r → ℝ) (p : Triple α) (x : E) :
    inner ℝ (syn u c p) x = ∑ k, c (p, k) * inner ℝ (u p k) x := by
  unfold syn
  rw [sum_inner]
  apply Finset.sum_congr rfl
  intro k _
  rw [real_inner_smul_left]

/-- (F4) `⟪syn p, syn q⟫ = 0` when `p`, `q` are adjacent. -/
theorem inner_syn_syn_adj (u : Triple α → Fin r → E)
    (h_orth : ∀ p q, Edge p q → ∀ k l, inner ℝ (u p k) (u q l) = 0)
    (c : Triple α × Fin r → ℝ) {p q : Triple α} (hpq : Edge p q) :
    inner ℝ (syn u c p) (syn u c q) = 0 := by
  rw [inner_syn_left]
  apply Finset.sum_eq_zero
  intro k _
  rw [inner_u_syn_adj u h_orth c hpq k, mul_zero]

/-- (F5) `⟪syn p, syn p⟫ = wt p`. -/
theorem inner_syn_self (u : Triple α → Fin r → E) (h_on : ∀ p, Orthonormal ℝ (u p))
    (c : Triple α × Fin r → ℝ) (p : Triple α) :
    inner ℝ (syn u c p) (syn u c p) = wt c p := by
  rw [inner_syn_left]
  unfold wt
  apply Finset.sum_congr rfl
  intro k _
  rw [inner_u_syn_self u h_on c p k, sq]



def synthesisMap (u : Triple α → Fin r → E) :
    EuclideanSpace ℝ (Triple α × Fin r) →ₗ[ℝ] (α → E) where
  toFun v := point (syn u v.ofLp)
  map_add' v w := by
    classical
    funext a
    change collect (syn u (v+w).ofLp) _ = collect (syn u v.ofLp) _ + collect (syn u w.ofLp) _
    simp only [WithLp.ofLp_add, collect, syn_add, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro q _
    split_ifs <;> simp
  map_smul' c v := by
    classical
    funext a
    change collect (syn u (c • v).ofLp) _ = c • collect (syn u v.ofLp) _
    simp only [WithLp.ofLp_smul, collect, syn_smul, Finset.smul_sum]
    apply Finset.sum_congr rfl; intro q _
    split_ifs <;> simp

theorem trace_bound {ι : Type*} [Fintype ι] (N : Submodule ℝ (EuclideanSpace ℝ ι))
    (hN : ∀ v ∈ N, ∀ i, 13 * (v i) ^ 2 ≤ 10 * ‖v‖ ^ 2) :
    13 * Module.finrank ℝ N ≤ 10 * Fintype.card ι := by
  obtain ⟨b, hb, hbN⟩ := TheoremL.exists_orthonormal_in_submodule N
  have key : ∀ i : ι, 13 * ∑ j, (b j i) ^ 2 ≤ 10 := by
    intro i
    have hs0 : 0 ≤ ∑ j, (b j i) ^ 2 := Finset.sum_nonneg (fun j _ => sq_nonneg _)
    obtain ⟨w, hw⟩ : ∃ w : EuclideanSpace ℝ ι, w = ∑ j, (b j i) • b j := ⟨_, rfl⟩
    have hwN : w ∈ N := by
      rw [hw]
      exact Submodule.sum_mem N (fun j _ => Submodule.smul_mem N _ (hbN j))
    have hwi : w i = ∑ j, (b j i) ^ 2 := by
      rw [hw, WithLp.ofLp_sum, Finset.sum_apply]
      apply Finset.sum_congr rfl
      intro j _
      rw [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, sq]
    have hwn : ‖w‖ ^ 2 = ∑ j, (b j i) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, hw, sum_inner]
      apply Finset.sum_congr rfl
      intro j _
      rw [real_inner_smul_left, hb.inner_right_fintype (fun j => b j i) j, sq]
    have h := hN w hwN i
    rw [hwi, hwn] at h
    by_contra! bad
    nlinarith only [h,mul_pos (show 0 < 13*(∑ j, (b j i)^2)-10 by linarith) (show 0 < ∑ j, (b j i)^2 by linarith)]
  have hnorm1 : ∀ j, ∑ i, (b j i) ^ 2 = 1 := by
    intro j
    have h1 : ‖b j‖ = 1 := hb.1 j
    have h2 := EuclideanSpace.real_norm_sq_eq (b j)
    rw [h1, one_pow] at h2
    exact h2.symm
  have hreal : (13 : ℝ) * (Module.finrank ℝ N : ℝ) ≤ 10 * (Fintype.card ι : ℝ) := by
    have e1 : (Module.finrank ℝ N : ℝ) = ∑ i, ∑ j, (b j i) ^ 2 := by
      rw [Finset.sum_comm]
      simp [hnorm1]
    rw [e1, Finset.mul_sum]
    calc ∑ i, 13 * ∑ j, (b j i) ^ 2 ≤ ∑ _i : ι, (10 : ℝ) :=
          Finset.sum_le_sum (fun i _ => key i)
      _ = 10 * (Fintype.card ι : ℝ) := by simp [mul_comm]
  exact_mod_cast hreal

theorem core [FiniteDimensional ℝ E] {n : ℕ} (hn : 3 ≤ n)
    (u : Triple (Fin n) → Fin r → E) (on : ∀ p, Orthonormal ℝ (u p))
    (edge : ∀ p q, Edge p q → ∀ i j, inner ℝ (u p i) (u q j) = 0) :
    r*(n-1)*(n-2) ≤ 26*Module.finrank ℝ E := by
  classical
  let T := synthesisMap u
  have ctr (v : EuclideanSpace ℝ (Triple (Fin n) × Fin r)) (hv : v ∈ LinearMap.ker T)
      (i : Triple (Fin n) × Fin r) : 13*(v i)^2 ≤ 10*‖v‖^2 := by
    have ker (a : Fin n) : point (syn u v.ofLp) a = 0 := congrFun (LinearMap.mem_ker.mp hv) a
    have h := pointwise (syn u v.ofLp) (fun p q e => inner_syn_syn_adj u edge v.ofLp e) ker i.1
    have e (p) : ‖syn u v.ofLp p‖^2 = wt v.ofLp p := by rw [←real_inner_self_eq_norm_sq,inner_syn_self u on]
    simp_rw [e] at h
    have hcoord : (v.ofLp (i.1,i.2))^2 ≤ wt v.ofLp i.1 :=
      Finset.single_le_sum (f:= fun j => (v.ofLp (i.1,j))^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i.2)
    have total : ‖v‖^2 = ∑ p, wt v.ofLp p := by rw [EuclideanSpace.real_norm_sq_eq,Fintype.sum_prod_type]; rfl
    rw [total]
    change 13*(v.ofLp (i.1,i.2))^2 ≤ _
    linarith
  have trace := trace_bound (LinearMap.ker T) ctr
  have rn := LinearMap.finrank_range_add_finrank_ker T
  have ran : Module.finrank ℝ (LinearMap.range T) ≤ Module.finrank ℝ (Fin n → E) := Submodule.finrank_le _
  rw [finrank_euclideanSpace] at rn
  have card : Fintype.card (Triple (Fin n)) = n.choose 3 := by
    let e : Triple (Fin n) ≃ ↥((Finset.univ : Finset (Fin n)).powersetCard 3) :=
      Equiv.subtypeEquivRight (fun s => by simp [Finset.mem_powersetCard])
    rw [Fintype.card_congr e,Fintype.card_coe,Finset.card_powersetCard,Finset.card_univ,Fintype.card_fin]
  simp only [Fintype.card_prod,Fintype.card_fin,card] at rn trace
  simp only [Module.finrank_pi_fintype,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at ran
  simp only [Nat.cast_id] at ran
  have three : 3*(n.choose 3*r) ≤ 13*(n*Module.finrank ℝ E) := by omega
  have ch : n*(n-1)*(n-2) = 6*(n.choose 3) := by
    have h := Nat.descFactorial_eq_factorial_mul_choose n 3
    simpa [Nat.descFactorial_succ, Nat.factorial, mul_comm, mul_left_comm, mul_assoc] using h
  have hn' : 0<n := by omega
  apply Nat.le_of_mul_le_mul_left (c:=n) _ hn'
  calc n*(r*(n-1)*(n-2)) = r*(6*(n.choose 3)) := by rw [←ch]; ring
       _ ≤ n*(26*Module.finrank ℝ E) := by nlinarith only [three]

theorem real_projective {n r : ℕ} (hn : 3 ≤ n) [FiniteDimensional ℝ E]
    (V : Triple (Fin n) → Submodule ℝ E) (hr : ∀ p, Module.finrank ℝ (V p) = r)
    (ho : ∀ p q, Edge p q → V p ⟂ V q) : r*(n-1)*(n-2) ≤ 26*Module.finrank ℝ E := by
  choose b hb hbV using fun p => TheoremL.exists_orthonormal_in_submodule (V p)
  exact core hn (fun p k => b p (Fin.cast (hr p).symm k))
    (fun p => (hb p).comp (Fin.cast (hr p).symm) (Fin.cast_injective _))
    (fun p q hpq k l => (ho p q hpq).inner_eq (hbV p _) (hbV q _))

theorem hermitian_projective {n r : ℕ} (hn : 3 ≤ n) {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
    (V : Triple (Fin n) → Submodule ℂ F) (hr : ∀ p, Module.finrank ℂ (V p) = r)
    (ho : ∀ p q, Edge p q → V p ⟂ V q) : r*(n-1)*(n-2) ≤ 26*Module.finrank ℂ F := by
  have h := real_projective (E:=TheoremL.RealForm F) (r:=2*r) hn (fun p => TheoremL.realSub (V p))
    (fun p => by rw [TheoremL.finrank_realSub,hr]) (fun p q hpq => TheoremL.realSub_isOrtho (ho p q hpq))
  rw [TheoremL.finrank_realForm] at h
  nlinarith only [h]

end
end StarKernel
#print axioms StarKernel.real_projective
#print axioms StarKernel.hermitian_projective
