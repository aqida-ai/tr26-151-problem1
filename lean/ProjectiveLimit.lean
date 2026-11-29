import BlockPacking
import Theorem1_StarKernel
import Mathlib.Topology.Order.Basic
namespace TripleCost
open Filter Finset
open scoped Topology BigOperators
noncomputable section

def weight (n : ℕ) : ℝ := ((n-1:ℕ):ℝ)*((n-2:ℕ):ℝ)
def normCost (n D r : ℕ) : ℝ := (D:ℝ)/((r:ℝ)*weight n)
def values (n : ℕ) : Set ℝ := {x | ∃ D r : ℕ, 0<r ∧ Rep n D r ∧ x=normCost n D r}
def normalizedRank (n : ℕ) := sInf (values n)
def allValues : Set ℝ := {x | ∃ n : ℕ, 3≤n ∧ x∈values n}
def c_f := sInf allValues

lemma wt_pos {n : ℕ} (h : 3 ≤ n) : 0 < weight n := by
  unfold weight
  exact mul_pos (by exact_mod_cast (show 0<n-1 by omega)) (by exact_mod_cast (show 0<n-2 by omega))
lemma bound_rep {n D r : ℕ} (hn : 3 ≤ n) (h : Rep n D r) :
    r*(n-1)*(n-2) ≤ 26*D := by
  obtain ⟨u,hu,he⟩ := h
  let v (p : T (Fin n)) (i : Fin r) : EuclideanSpace ℝ (Fin D) := WithLp.toLp 2 (u p i)
  have dot_eq (p q) (i j) : inner ℝ (v p i) (v q j) = dot (u p i) (u q j) := by
    rw [PiLp.inner_apply]; unfold dot
    apply Finset.sum_congr rfl; intro a _
    change u q j a * u p i a = _; ring
  have h := StarKernel.core hn v (fun p => orthonormal_iff_ite.mpr (fun i j => by rw [dot_eq]; exact hu p i j))
    (fun p q e i j => by rw [dot_eq]; exact he p q e i j)
  simpa [finrank_euclideanSpace] using h

lemma value_bdd (n : ℕ) : BddBelow (values n) := by
  refine ⟨0,?_⟩
  rintro _ ⟨D,r,_,_,rfl⟩
  unfold normCost weight; positivity

lemma all_nonempty : allValues.Nonempty :=
  ⟨normCost 9 8 1,9,by decide,8,1,by decide,nine,rfl⟩

lemma all_lower : (1/26:ℝ) ∈ lowerBounds allValues := by
  rintro _ ⟨n,hn,D,r,hr,rep,rfl⟩
  have h : (r:ℝ)*((n-1:ℕ):ℝ)*((n-2:ℕ):ℝ) ≤ 26*(D:ℝ) := by exact_mod_cast bound_rep hn rep
  have pos := mul_pos (show (0:ℝ)<r by exact_mod_cast hr) (wt_pos hn)
  apply (le_div_iff₀ pos).2
  unfold weight; linarith only [h]
lemma constant_interval : (1/26:ℝ) ≤ c_f ∧ c_f ≤ 1/7 := by
  constructor
  · exact le_csInf all_nonempty all_lower
  · have h := csInf_le (show BddBelow allValues from ⟨_,all_lower⟩)
      (show normCost 9 8 1 ∈ allValues from ⟨9,by decide,8,1,by decide,nine,rfl⟩)
    norm_num [normCost,weight,c_f] at h ⊢
    exact h

lemma choose3_real (n : ℕ) : 6*(n.choose 3:ℝ) = (n:ℝ)*weight n := by
  have h := Nat.descFactorial_eq_factorial_mul_choose n 3
  have eqn : 6*(n.choose 3) = n*(n-1)*(n-2) := by
    simpa [Nat.descFactorial_succ,Nat.factorial,mul_comm,mul_left_comm,mul_assoc] using h.symm
  unfold weight
  push_cast [← Nat.cast_mul] at *
  exact_mod_cast (by simpa [mul_assoc] using eqn : 6*(n.choose 3)=n*((n-1)*(n-2)))

lemma packed_bound {n s D r : ℕ} (hs : 3 ≤ s) (hn : s ≤ n) (hr : 0<r) (rep : Rep s D r) :
    normalizedRank n ≤ normCost s D r * ((n:ℝ)/((s:ℝ)*(n/s:ℕ))) := by
  obtain ⟨k,hk,count,rep'⟩ := packing hs hn rep
  let P := Fintype.card (Equiv.Perm (Fin n))
  have hp : 0 < P := Fintype.card_pos
  have nc : normalizedRank n ≤ normCost n (P*D) (k*r) :=
    csInf_le (value_bdd n) ⟨P*D,k*r,Nat.mul_pos hk hr,rep',rfl⟩
  apply nc.trans
  have hq : (0:ℝ) < (n/s:ℕ) := by exact_mod_cast Nat.div_pos hn (by omega : 0<s)
  have hp' : (0:ℝ)<P := by exact_mod_cast hp
  have hk' : (0:ℝ)<k := by exact_mod_cast hk
  have hr' : (0:ℝ)<r := by exact_mod_cast hr
  have hs' : (0:ℝ)<s := by exact_mod_cast (show 0<s by omega)
  have wn := wt_pos (n:=n) (by omega)
  have ws := wt_pos hs
  have eqc : (k:ℝ)*(n.choose 3:ℝ) = (P:ℝ)*((n/s:ℕ)*(s.choose 3:ℝ)) := by exact_mod_cast count
  have eqw : (k:ℝ)*n*weight n = (P:ℝ)*(n/s:ℕ)*s*weight s := by
    linear_combination 6*eqc - (k:ℝ)*choose3_real n + (P:ℝ)*(n/s:ℕ)*choose3_real s
  unfold normCost
  push_cast
  apply le_of_eq
  field_simp (disch := positivity)
  linear_combination -(D:ℝ)*eqw

lemma basis_rep (n : ℕ) : Rep n (Fintype.card (T (Fin n))) 1 := by
  classical
  let e := Fintype.equivFin (T (Fin n))
  let v (p : T (Fin n)) (_ : Fin 1) (a : Fin (Fintype.card (T (Fin n)))) : ℝ := if e p=a then 1 else 0
  refine ⟨v,?_,?_⟩
  · intro p i j; simp [v,dot,Subsingleton.elim i j]
  · intro p q hadj i j
    have h : p ≠ q := by rintro rfl; simp [p.property] at hadj
    simp [v,dot,ite_mul,mul_ite,e.injective.ne h,e.injective.ne h.symm]

theorem tendsto_normalized : Tendsto normalizedRank atTop (𝓝 c_f) := by
  apply tendsto_order.2
  constructor
  · intro b hb
    filter_upwards [eventually_ge_atTop 3] with n hn
    apply hb.trans_le
    have ne : (values n).Nonempty := ⟨_,_,1,by decide,basis_rep n,rfl⟩
    apply le_csInf ne
    intro x hx
    exact csInf_le (show BddBelow allValues from ⟨_,all_lower⟩) (show x ∈ allValues from ⟨n,hn,hx⟩)
  · intro b hb
    obtain ⟨x,⟨s,hs,D,r,hr,rep,rfl⟩,hx⟩ := exists_lt_of_csInf_lt all_nonempty hb
    let B := normCost s D r
    have slack : 0 < b-B := sub_pos.mpr hx
    have Bpos : 0 ≤ B := by dsimp [B,normCost,weight]; positivity
    have bpos : 0<b := lt_of_le_of_lt Bpos hx
    obtain ⟨N,hN⟩ := exists_nat_gt (b*(s:ℝ)/(b-B))
    filter_upwards [eventually_ge_atTop (max s N)] with n hn
    have hsn : s ≤ n := (le_max_left _ _).trans hn
    have hnN : (N:ℝ) ≤ n := by exact_mod_cast (le_max_right s N).trans hn
    have h1 := (div_lt_iff₀ slack).mp (hN.trans_le hnN)
    have hmod := Nat.mod_lt n (by omega : 0 < s)
    have hsplit := Nat.mod_add_div n s
    have hc : n < s*(n/s)+s := by omega
    have hx' : (n:ℝ) < (s:ℝ)*(n/s:ℕ) + s := by exact_mod_cast hc
    have hq : 0 < (n/s:ℕ) := Nat.div_pos hsn (by omega)
    have hden : 0 < (s:ℝ)*(n/s:ℕ) := by positivity
    refine (packed_bound hs hsn hr rep).trans_lt ?_
    change B*(_/_) < b
    rw [← mul_div_assoc]
    apply (div_lt_iff₀ hden).2
    nlinarith only [h1,mul_lt_mul_of_pos_left hx' bpos]

end
end TripleCost
#print axioms TripleCost.constant_interval
#print axioms TripleCost.tendsto_normalized
