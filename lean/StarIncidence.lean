import TheoremL
import Mathlib.Data.Finset.Slice

namespace StarKernel
open Finset
open scoped BigOperators
noncomputable section
variable {α : Type*} [Fintype α] [DecidableEq α]
abbrev Triple (α : Type*) [DecidableEq α] := {q : Finset α // q.card = 3}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def collect {F : Type*} [AddCommMonoid F] (f : Triple α → F) (condition : Triple α → Prop) : F := by
  classical exact ∑ q, if condition q then f q else 0

def point (w : Triple α → E) (a : α) := collect w (fun q => a ∈ q.val)
def pairSum {F : Type*} [AddCommMonoid F] (w : Triple α → F) (a b : α) :=
  collect w (fun q => a ∈ q.val ∧ b ∈ q.val)

def atSet {F : Type*} [Zero F] (w : Triple α → F) (s : Finset α) : F :=
  if h : s.card = 3 then w ⟨s,h⟩ else 0

lemma extend_pair (q : Triple α) {a b : α} (hab : a ≠ b) (ha : a ∈ q.val) (hb : b ∈ q.val) :
    ∃ c : α, c ≠ a ∧ c ≠ b ∧ q.val = {a,b,c} := by
  have hsub : ({a,b} : Finset α) ⊆ q.val := by
    intro x hx; simp only [mem_insert,mem_singleton] at hx; rcases hx with rfl|rfl <;> assumption
  have hcard : (q.val \ {a,b}).card = 1 := by
    rw [card_sdiff_of_subset hsub, q.property]
    simp [hab]
  obtain ⟨c,hc⟩ := card_eq_one.mp hcard
  have hc' : c ∈ q.val \ {a,b} := by rw [hc]; simp
  have hU := Finset.union_sdiff_of_subset hsub
  rw [hc] at hU
  refine ⟨c, ?_, ?_, ?_⟩
  · simpa using (show c ≠ a from fun h => (Finset.mem_sdiff.mp hc').2 (by simp [h]))
  · exact fun h => (Finset.mem_sdiff.mp hc').2 (by simp [h])
  · calc q.val = {a,b} ∪ {c} := hU.symm
         _ = {a,b,c} := by ext x; simp

lemma pair_param {F : Type*} [AddCommMonoid F] (w : Triple α → F)
    {a b : α} (hab : a ≠ b) :
    pairSum w a b = ∑ x, atSet w {a,b,x} := by
  classical
  have expan (x : α) : atSet w {a,b,x} = ∑ q : Triple α, if q.val = {a,b,x} then w q else 0 := by
    unfold atSet
    split_ifs with h
    · let q₀ : Triple α := ⟨{a,b,x},h⟩
      have hh (q : Triple α) : q.val = {a,b,x} ↔ q = q₀ := ⟨fun e => Subtype.ext e, fun e => congrArg Subtype.val e⟩
      simp_rw [hh]; simp [q₀]
    · have hh (q : Triple α) : q.val ≠ {a,b,x} := fun e => h (e ▸ q.property)
      simp [hh]
  simp_rw [expan]
  rw [Finset.sum_comm]
  unfold pairSum collect
  apply Finset.sum_congr rfl
  intro q _
  by_cases ha : a ∈ q.val <;> by_cases hb : b ∈ q.val
  · obtain ⟨c,hca,hcb,hq⟩ := extend_pair q hab ha hb
    have hx (x : α) : q.val = {a,b,x} ↔ x = c := by
      constructor
      · intro h
        have hc : c ∈ ({a,b,x} : Finset α) := h ▸ (by rw [hq]; simp : c ∈ q.val)
        simpa [hca,hcb,eq_comm] using hc
      · rintro rfl; exact hq
    simp_rw [hx]; simp [ha,hb]
  all_goals
    have hh (x : α) : q.val ≠ {a,b,x} := by intro h; first | exact ha (h ▸ (by simp)) | exact hb (h ▸ (by simp))
    simp [ha,hb,hh]

lemma pair_comm {F : Type*} [AddCommMonoid F] (w : Triple α → F) (a b : α) :
    pairSum w a b = pairSum w b a := by
  classical
  unfold pairSum collect
  apply Finset.sum_congr rfl; intro q _
  by_cases ha : a ∈ q.val <;> by_cases hb : b ∈ q.val <;> simp [ha,hb]

def Edge (p q : Triple α) := (p.val ∩ q.val).card = 1

lemma inner_collect (u : E) (w : Triple α → E) (P : Triple α → Prop) :
    inner ℝ u (collect w P) = collect (fun q => inner ℝ u (w q)) P := by
  classical
  unfold collect
  rw [inner_sum]
  apply Finset.sum_congr rfl
  intro q _
  split_ifs <;> simp

lemma first_eq (w : Triple α → E) (orth : ∀ p q, Edge p q → inner ℝ (w p) (w q) = 0)
    (ker : ∀ a, point w a = 0) (p : Triple α) {a b c : α}
    (hp : p.val = {a,b,c}) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    inner ℝ (w p) (pairSum w a b) + inner ℝ (w p) (pairSum w a c) =
      inner ℝ (w p) (w p) := by
  classical
  have h : inner ℝ (w p) (pairSum w a b) + inner ℝ (w p) (pairSum w a c) =
      inner ℝ (w p) (point w a) + inner ℝ (w p) (w p) := by
    unfold pairSum point
    rw [inner_collect, inner_collect, inner_collect]
    unfold collect
    have single : inner ℝ (w p) (w p) = ∑ q : Triple α, if q = p then inner ℝ (w p) (w q) else 0 := by simp
    conv_rhs => rhs; rw [single]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro q _
    by_cases he : q = p
    · subst q; simp [hp]
    by_cases ha : a ∈ q.val <;> by_cases hb : b ∈ q.val <;> by_cases hc : c ∈ q.val <;>
      simp [ha,hb,hc,he]
    · exfalso
      apply he
      apply Subtype.ext
      symm
      apply Finset.eq_of_subset_of_card_le
      · rw [hp]; intro x hx; simp only [mem_insert,mem_singleton] at hx; rcases hx with rfl|rfl|rfl <;> assumption
      · simp [p.property,q.property]
    · symm
      apply orth
      unfold Edge
      have e : p.val ∩ q.val = {a} := by ext x; rw [hp]; simp; grind
      simp [e]
  simpa [ker a] using h

lemma half_at (w : Triple α → E) (orth : ∀ p q, Edge p q → inner ℝ (w p) (w q) = 0)
    (ker : ∀ a, point w a = 0) (p : Triple α) {a b : α} (hab : a ≠ b)
    (ha : a ∈ p.val) (hb : b ∈ p.val) :
    2 * inner ℝ (w p) (pairSum w a b) = ‖w p‖^2 := by
  obtain ⟨c,hca,hcb,hp⟩ := extend_pair p hab ha hb
  have p₂ : p.val = {b,a,c} := hp.trans (by ext; simp; tauto)
  have p₃ : p.val = {c,a,b} := hp.trans (by ext; simp; tauto)
  have h1 := first_eq w orth ker p hp hab (Ne.symm hca) (Ne.symm hcb)
  have h2 := first_eq w orth ker p p₂ (Ne.symm hab) (Ne.symm hcb) (Ne.symm hca)
  have h3 := first_eq w orth ker p p₃ hca hcb hab
  rw [pair_comm w b a] at h2
  rw [pair_comm w c a,pair_comm w c b] at h3
  rw [← real_inner_self_eq_norm_sq]
  linarith

lemma pair_energy (w : Triple α → E) (orth : ∀ p q, Edge p q → inner ℝ (w p) (w q) = 0)
    (ker : ∀ a, point w a = 0) {a b : α} (hab : a ≠ b) :
    2*‖pairSum w a b‖^2 = pairSum (fun q => ‖w q‖^2) a b := by
  classical
  rw [← real_inner_self_eq_norm_sq]
  conv_lhs => arg 2; lhs; unfold pairSum collect
  rw [sum_inner, Finset.mul_sum]
  unfold pairSum collect
  apply Finset.sum_congr rfl
  intro q _
  by_cases h : a ∈ q.val ∧ b ∈ q.val
  · simpa [h,pairSum,collect] using half_at w orth ker q hab h.1 h.2
  · simp [h]

end
end StarKernel
