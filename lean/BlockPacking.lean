import ProjectiveAverage
namespace TripleCost
open Finset
noncomputable section

def posBlock {n s : ℕ} (i : Fin (n/s)) : Fin s ↪ Fin n :=
  (Function.Embedding.sectR i (Fin s)).trans
    (finProdFinEquiv.toEmbedding.trans (Fin.castLEEmb (Nat.div_mul_le_self n s)))

def packet {n s : ℕ} (z : Fin (n/s) × T (Fin s)) : T (Fin n) :=
  push (posBlock z.1) z.2

lemma block_coords {n s : ℕ} {i j : Fin (n/s)} {a b : Fin s}
    (he : posBlock i a = posBlock j b) : i=j ∧ a=b := by
  change (Fin.castLEEmb (Nat.div_mul_le_self n s) (finProdFinEquiv (i,a))) = (Fin.castLEEmb (Nat.div_mul_le_self n s) (finProdFinEquiv (j,b))) at he
  have h := finProdFinEquiv.injective ((Fin.castLEEmb (Nat.div_mul_le_self n s)).injective he)
  exact ⟨congrArg Prod.fst h,congrArg Prod.snd h⟩

lemma common_block {n s : ℕ} (z w : Fin (n/s) × T (Fin s)) {x : Fin n}
    (hz : x ∈ (packet z).val) (hw : x ∈ (packet w).val) : z.1=w.1 := by
  obtain ⟨a,_,ha⟩ := Finset.mem_map.mp hz
  obtain ⟨b,_,hb⟩ := Finset.mem_map.mp hw
  exact (block_coords (ha.trans hb.symm)).1

lemma packet_inj {n s : ℕ} : Function.Injective (@packet n s) := by
  rintro ⟨i,p⟩ ⟨j,q⟩ he
  have ne : (packet (i,p)).val.Nonempty := Finset.card_pos.mp (by rw [(packet (i,p)).property];decide)
  obtain ⟨x,hx⟩ := ne
  have h := common_block (i,p) (j,q) hx (he ▸ hx)
  change i=j at h
  subst j
  exact Prod.ext rfl ((push_injective _) he)

lemma packet_edge {n s : ℕ} (z w : Fin (n/s) × T (Fin s))
    (h : ((packet z).val ∩ (packet w).val).card=1) : (z.2.val ∩ w.2.val).card=1 := by
  have ne := Finset.card_pos.mp (by omega : 0 < ((packet z).val ∩ (packet w).val).card)
  obtain ⟨x,hx⟩ := ne
  have he := common_block z w (Finset.mem_inter.mp hx).1 (Finset.mem_inter.mp hx).2
  rcases z with ⟨i,p⟩; rcases w with ⟨j,q⟩
  change i=j at he; subst j
  change ((push (posBlock i) p).val ∩ (push (posBlock i) q).val).card=1 at h
  rwa [push_inter] at h

theorem packing {n s D r : ℕ} (hs : 3 ≤ s) (hn : s ≤ n) (R : Rep s D r) :
    ∃ k, 0 < k ∧ k * n.choose 3 =
      (Fintype.card (Equiv.Perm (Fin n))) * ((n/s)*s.choose 3) ∧
      Rep n (Fintype.card (Equiv.Perm (Fin n))*D) (k*r) := by
  obtain ⟨v,vo,ve⟩ := R
  have pos : 0 < Fintype.card (T (Fin n)) := by rw [card_T,Fintype.card_fin]; exact Nat.choose_pos (by omega)
  let p := Classical.choice (Fintype.card_pos_iff.mp pos)
  obtain ⟨k,hk,rep⟩ := average (@packet n s) packet_inj (fun z => v z.2)
    (fun z => vo z.2) (fun z w he => ve _ _ (packet_edge z w he)) p
  simp only [Fintype.card_prod, Fintype.card_fin,card_T] at hk
  refine ⟨k,?_,hk,rep⟩
  have h1 := Nat.div_pos hn (by omega : 0 < s)
  have h2 := Nat.choose_pos hs
  have h3 := Fintype.card_pos (α:=Equiv.Perm (Fin n))
  by_contra! hz
  have h4 : k=0 := by omega
  rw [h4,zero_mul] at hk
  have h5 : 0 < Fintype.card (Equiv.Perm (Fin n))*((n/s)*s.choose 3) := by positivity
  omega
end
end TripleCost
#print axioms TripleCost.packing
