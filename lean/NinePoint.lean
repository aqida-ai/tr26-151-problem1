import TheoremL
namespace TripleCost
open Finset
open scoped BigOperators
noncomputable section

abbrev T (α : Type*) := {p : Finset α // p.card = 3}
def dot {J : Type*} [Fintype J] (v w : J → ℝ) := ∑ j, v j*w j
def frame {α J I : Type*} [DecidableEq α] [Fintype J] [DecidableEq I]
    (u : T α → I → J → ℝ) : Prop :=
    (∀ p i j, dot (u p i) (u p j) = if i = j then 1 else 0) ∧
    (∀ p q, (p.val ∩ q.val).card=1 → ∀ i j, dot (u p i) (u q j)=0)
def Rep (n D r : ℕ) : Prop := ∃ u : T (Fin n) → Fin r → Fin D → ℝ, frame u

def bit {n : ℕ} (p : T (Fin n)) (i : Fin n) : ℝ := if i ∈ p.val then 1 else 0

lemma mass {n : ℕ} (p : T (Fin n)) : ∑ i, bit p i = 3 := by
  classical
  unfold bit
  simp [Finset.sum_boole, p.property]

lemma overlap {n : ℕ} (p q : T (Fin n)) : ∑ i, bit p i * bit q i = ((p.val ∩ q.val).card : ℝ) := by
  classical
  have he i : bit p i * bit q i = if i ∈ p.val ∩ q.val then (1:ℝ) else 0 := by
    by_cases hp : i ∈ p.val <;> by_cases hq : i ∈ q.val <;> simp [bit,hp,hq]
  simp_rw [he]
  simp [Finset.sum_boole]
  congr 1; ext i; simp

/-- Integral coordinates obtained by reflecting the nine-point zero-sum vectors
    into the final eight coordinates. -/
def root (p : T (Fin 9)) (i : Fin 8) : ℝ := 2*bit p i.succ + bit p 0 - 1

lemma root_gram (p q : T (Fin 9)) : dot (root p) (root q) = 4*(((p.val ∩ q.val).card : ℝ)-1) := by
  have hp := mass p
  have hq := mass q
  have hpq := overlap p q
  rw [Fin.sum_univ_succ] at hp hq hpq
  unfold dot root
  have expan (i : Fin 8) :
      (2*bit p i.succ + bit p 0 - 1)*(2*bit q i.succ + bit q 0 - 1) =
      4*(bit p i.succ*bit q i.succ) + (2*(bit q 0-1))*bit p i.succ +
      (2*(bit p 0-1))*bit q i.succ + (bit p 0-1)*(bit q 0-1) := by ring
  simp_rw [expan]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
  rw [show (∑ i : Fin 8, bit p i.succ) = 3-bit p 0 by linarith,
      show (∑ i : Fin 8, bit q i.succ) = 3-bit q 0 by linarith,
      show (∑ i : Fin 8, bit p i.succ*bit q i.succ) =
        ((p.val ∩ q.val).card : ℝ)-bit p 0*bit q 0 by linarith]
  ring

theorem nine : Rep 9 8 1 := by
  let u : T (Fin 9) → Fin 1 → Fin 8 → ℝ := fun p _ i => root p i / Real.sqrt 8
  have scale (p q : T (Fin 9)) (i j : Fin 1) : dot (u p i) (u q j) = dot (root p) (root q) / 8 := by
    unfold dot u
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl; intro a _
    rw [div_mul_div_comm, ←sq, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 8)]
  refine ⟨u, ?_, ?_⟩
  · intro p i j
    rw [scale p p i j,root_gram,Finset.inter_self,p.property,if_pos (Subsingleton.elim i j)]
    norm_num
  · intro p q h i j
    rw [scale p q i j,root_gram,h]; norm_num
end
end TripleCost
#print axioms TripleCost.nine
