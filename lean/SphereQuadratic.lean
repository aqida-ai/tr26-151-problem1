import Sphere
import Mathlib.Logic.Equiv.Fin.Basic
namespace SphereRate
open Finset
open scoped BigOperators
noncomputable section

def tensorEntry {b : ℕ} (x : Fin b → ℝ) (i j : Fin b) :=
    x i*x j - if i=j then 1/(b:ℝ) else 0

lemma gram_tensor {b : ℕ} (hb : 0 < b) (x y : Fin b → ℝ) :
    (∑ i, ∑ j, tensorEntry x i j * tensorEntry y i j) =
    (dot x y)^2 - dot x x/(b:ℝ) - dot y y/(b:ℝ) + 1/(b:ℝ) := by
  classical
  have hp : (b:ℝ) ≠ 0 := by positivity
  have expand (i j : Fin b) : tensorEntry x i j * tensorEntry y i j =
      (x i*y i)*(x j*y j) -
      (if i=j then x i*x i / (b:ℝ) else 0) -
      (if i=j then y i*y i / (b:ℝ) else 0) +
      (if i=j then (1/(b:ℝ))^2 else 0) := by
    by_cases he : i=j
    · subst j; simp [tensorEntry]; ring
    · simp [tensorEntry,he]; ring
  simp_rw [expand]
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum]
  simp [Finset.sum_ite_eq,Finset.sum_div,←Finset.sum_mul,dot,hp] <;> field_simp <;> ring

def quadratic {b : ℕ} (x : Fin b → ℝ) (k : Fin (b*b)) : ℝ :=
  tensorEntry x (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2 /
    Real.sqrt (1-1/(b:ℝ))

theorem quadratic_addition {b : ℕ} (hb : 2 ≤ b) (x y : Fin b → ℝ)
    (hx : dot x x=1) (hy : dot y y=1) :
    dot (quadratic x) (quadratic y) =
      ((dot x y)^2 - 1/(b:ℝ))/(1-1/(b:ℝ)) := by
  have hp : 1 < (b:ℝ) := by exact_mod_cast (show 1<b by omega)
  have ht : 0 < 1-1/(b:ℝ) := by have := one_div_lt_one_div_of_lt (by norm_num : (0:ℝ)<1) hp; linarith
  unfold quadratic dot
  rw [← finProdFinEquiv.sum_comp]
  simp only [Equiv.symm_apply_apply,Fintype.sum_prod_type]
  simp_rw [div_mul_div_comm,← sq,Real.sq_sqrt ht.le]
  simp_rw [←Finset.sum_div]
  rw [gram_tensor (by omega) x y,hx,hy]
  unfold dot
  ring

theorem degree_two_lift {n : ℕ} (hn : 1≤n) {δ : ℝ} (hδ : δ<1)
    (hs : δ ≤ 1 / Real.sqrt ((n+1:ℕ):ℝ)) :
    ∃ f : (Fin n → ℝ) → Fin ((n+1)*(n+1)) → ℝ,
      (∀ x, dot x x=1 → dot (f x) (f x)=1) ∧
      (∀ x y, dot x x=1 → dot y y=1 → dot x y=δ → dot (f x) (f y)=0) := by
  let b : ℕ := n+1
  have hb : 2≤b := by dsimp [b]; omega
  have hb' : (1:ℝ)<b := by exact_mod_cast (show 1<b by omega)
  have pos : 0 < 1-1/(b:ℝ) := by have := one_div_lt_one_div_of_lt (by norm_num : (0:ℝ)<1) hb'; linarith
  have sqr : 1 ≤ Real.sqrt (b:ℝ) := (Real.one_le_sqrt).mpr hb'.le
  apply orthogonalize hδ hs ((div_le_one (by positivity)).mpr sqr)
    (fun t => (t^2-1/(b:ℝ))/(1-1/(b:ℝ))) (Y:=fun x => quadratic x)
  · change ((1:ℝ)^2-1/(b:ℝ))/(1-1/(b:ℝ))=1
    rw [one_pow,div_self pos.ne']
  · dsimp [b] at *
    rw [div_pow,Real.sq_sqrt (by positivity)]
    simp
  · exact quadratic_addition hb

end
end SphereRate
#print axioms SphereRate.quadratic_addition
#print axioms SphereRate.degree_two_lift
