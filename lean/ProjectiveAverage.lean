import NinePoint
import Mathlib.Data.Finset.Slice
import Mathlib.Logic.Equiv.Fin.Basic

namespace TripleCost
open Finset
open scoped BigOperators
noncomputable section

def push {α β : Type*} (e : α ↪ β) (p : T α) : T β := ⟨p.val.map e, by simp [p.property]⟩

lemma push_injective {α β : Type*} (e : α ↪ β) : Function.Injective (push e) := by
  intro p q h; exact Subtype.ext (Finset.map_injective e (congrArg Subtype.val h))
lemma push_trans {α β γ : Type*} (f : α ↪ β) (g : β ↪ γ) (p : T α) :
    push g (push f p) = push (f.trans g) p := Subtype.ext (Finset.map_map _ _ _)
lemma push_inter {α β : Type*} [DecidableEq α] [DecidableEq β] (e : α ↪ β) (p q : T α) :
    ((push e p).val ∩ (push e q).val).card = (p.val ∩ q.val).card := by
  change (p.val.map e ∩ q.val.map e).card = _
  rw [← Finset.map_inter,Finset.card_map]
lemma card_T {α : Type*} [Fintype α] [DecidableEq α] : Fintype.card (T α) = (Fintype.card α).choose 3 := by
  let e : T α ≃ ↥((Finset.univ : Finset α).powersetCard 3) :=
    Equiv.subtypeEquivRight (fun s => by simp [Finset.mem_powersetCard])
  rw [Fintype.card_congr e,Fintype.card_coe,Finset.card_powersetCard,Finset.card_univ]

lemma transitive {α : Type*} [Fintype α] [DecidableEq α] (p q : T α) :
    ∃ g : Equiv.Perm α, push g.toEmbedding p = q := by
  classical
  let P := fun x : α => x ∈ p.val
  let Q := fun x : α => x ∈ q.val
  have hp : Fintype.card {x // P x} = Fintype.card {x // Q x} := by
    change Fintype.card p.val = Fintype.card q.val
    simp [p.property,q.property]
  let inside := Fintype.equivOfCardEq hp
  let outside := Fintype.equivOfCardEq (show Fintype.card {x // ¬P x} = Fintype.card {x // ¬Q x} by
    rw [Fintype.card_subtype_compl,Fintype.card_subtype_compl,hp])
  let g := ((Equiv.sumCompl P).symm.trans (Equiv.sumCongr inside outside)).trans (Equiv.sumCompl Q)
  have test (x : α) : Q (g x) ↔ P x := by
    by_cases h : P x
    · have hq : Q (g x) := by simpa [g,h] using (inside ⟨x,h⟩).property
      simp [hq,h]
    · have hq : ¬Q (g x) := by simpa [g,h] using (outside ⟨x,h⟩).property
      simp [hq,h]
  refine ⟨g,Subtype.ext ?_⟩
  ext y
  change y ∈ p.val.map g.toEmbedding ↔ Q y
  rw [Finset.mem_map]
  constructor
  · rintro ⟨x,hx,rfl⟩; exact (test x).mpr hx
  · intro hy; exact ⟨g.symm y, (test _).mp (by simpa using hy),g.apply_symm_apply _⟩

def put {S J : Type*} [DecidableEq S] (s : S) (v : J → ℝ) (a : S × J) :=
  if s = a.1 then v a.2 else 0
lemma dot_put {S J : Type*} [Fintype S] [Fintype J] [DecidableEq S] (s t : S) (v w : J → ℝ) :
    dot (put s v) (put t w) = if s=t then dot v w else 0 := by
  classical
  unfold dot put
  rw [Fintype.sum_prod_type]
  by_cases h : s=t
  · subst t; simp [ite_mul, mul_ite, Finset.sum_ite_irrel]
  · simp [ite_mul, mul_ite, Finset.sum_ite_irrel,h,Ne.symm h]

def copies {α Z : Type*} [Fintype α] [DecidableEq α] (g : Z → T α)
    (i : Equiv.Perm α × Z) := push i.1.toEmbedding (g i.2)

lemma fiber_count {α Z : Type*} [Fintype α] [DecidableEq α] [Fintype Z]
    (g : Z → T α) (p q : T α) :
    Fintype.card {i // copies g i = p} = Fintype.card {i // copies g i = q} := by
  classical
  obtain ⟨τ,hτ⟩ := transitive p q
  let e : Equiv.Perm (Equiv.Perm α × Z) :=
    (Equiv.prodCongr (Equiv.mulLeft τ) (Equiv.refl Z))
  have he (i : Equiv.Perm α × Z) : copies g (e i) = push τ.toEmbedding (copies g i) := by
    unfold copies
    rw [push_trans]; rfl
  apply Fintype.card_congr
  exact Equiv.subtypeEquiv e (fun i => by rw [he,←hτ]; exact (push_injective _).eq_iff.symm)

lemma dot_reindex {A B : Type*} [Fintype A] [Fintype B] (e : A ≃ B) (x y : B → ℝ) :
    dot (fun i => x (e i)) (fun i => y (e i)) = dot x y := by
  exact e.sum_comp (fun j => x j*y j)

/-- Average a partially defined representation over all ground permutations.
    Distinct entries of a packet need satisfy the edge constraint only on their common summand. -/
theorem average {n D r : ℕ} {Z : Type*} [Fintype Z] (g : Z → T (Fin n))
    (gi : Function.Injective g) (v : Z → Fin r → Fin D → ℝ)
    (vo : ∀ z i j, dot (v z i) (v z j) = if i=j then 1 else 0)
    (ve : ∀ z w, ((g z).val ∩ (g w).val).card=1 → ∀ i j, dot (v z i) (v w j)=0)
    (p₀ : T (Fin n)) :
    ∃ k, k * n.choose 3 = Fintype.card (Equiv.Perm (Fin n)) * Fintype.card Z ∧
      Rep n (Fintype.card (Equiv.Perm (Fin n))*D) (k*r) := by
  classical
  let I := fun p : T (Fin n) => {i // copies g i = p}
  let k := Fintype.card (I p₀)
  have count (p) : Fintype.card (I p) = k := fiber_count g p p₀
  have total := Fintype.card_congr (Equiv.sigmaFiberEquiv (copies g))
  simp only [Fintype.card_sigma,Fintype.card_prod] at total
  change (∑ p, Fintype.card (I p)) = _ at total
  simp only [count, Finset.sum_const,Finset.card_univ,nsmul_eq_mul,card_T,Fintype.card_fin] at total
  refine ⟨k,by simpa [mul_comm] using total,?_⟩
  let U (p) (i : I p × Fin r) : (Equiv.Perm (Fin n) × Fin D) → ℝ :=
    put i.1.val.1 (v i.1.val.2 i.2)
  let idx (p) : Fin (k*r) ≃ (I p × Fin r) := Fintype.equivOfCardEq (by simp [count])
  let out : Fin (Fintype.card (Equiv.Perm (Fin n))*D) ≃ (Equiv.Perm (Fin n) × Fin D) :=
    Fintype.equivOfCardEq (by simp)
  refine ⟨fun p i a => U p (idx p i) (out a), ?_, ?_⟩
  · intro p i j
    rw [dot_reindex]; unfold U; rw [dot_put]
    by_cases he : (idx p i).1.val.1 = (idx p j).1.val.1
    · have eqz : (idx p i).1.val.2 = (idx p j).1.val.2 := by
        apply gi; apply push_injective ((idx p j).1.val.1.toEmbedding)
        have a := (idx p i).1.property
        have b := (idx p j).1.property
        unfold copies at a b; rw [he] at a; exact a.trans b.symm
      rw [if_pos he,eqz,vo]
      have hi : (idx p i).2 = (idx p j).2 ↔ i=j := by
        refine ⟨fun h => (idx p).injective (Prod.ext (Subtype.ext (Prod.ext he eqz)) h),?_⟩
        rintro rfl; rfl
      simp only [hi]
    · have hij : i ≠ j := fun h => he (by rw [h])
      simp [he,hij]
  · intro p q he i j
    rw [dot_reindex]; unfold U; rw [dot_put]
    split_ifs with hs
    · apply ve
      rw [←(idx p i).1.property,←(idx q j).1.property] at he
      unfold copies at he
      rw [hs,push_inter] at he
      exact he
    · rfl

end
end TripleCost
