import Kpz.ThermalTransport.DifferenceMass

/-!
# Counting a pair of mixed differences in a fixed block decomposition

Each site can occur in either operand or in both. A block avoiding
the exceptional sites contributes an extra power if it has only one
occurrence. Summing over all pairs of subsets factors into independent
finite sums on the individual blocks.
-/

noncomputable section
open Finset Real

namespace Kpz.ThermalTransport.Difference

variable {ι : Type*} [DecidableEq ι] {S T b E A D : Finset ι}
    {L : List (Finset ι)}

def singleGain (C b S T : Finset ι) : ℕ :=
  if Disjoint C b ∧ (S ∩ b).card + (T ∩ b).card = 1 then 1 else 0

def gains (C S T : Finset ι) : List (Finset ι) → ℕ
  | [] => 0
  | b::L => singleGain C b S T + gains C S T L

def pairWeight (q : ℝ) (C : Finset ι) (L : List (Finset ι)) (S T : Finset ι) :=
  q^(S.card + T.card + gains C S T L)

def pairSum (q : ℝ) (C E : Finset ι) (L : List (Finset ι)) :=
  ∑ S ∈ E.powerset, ∑ T ∈ E.powerset, pairWeight q C L S T

theorem split_at (E b : Finset ι) {W : Type*} [AddCommMonoid W] (f : Finset ι → W) :
    ∑ S ∈ E.powerset, f S =
      ∑ A ∈ (E ∩ b).powerset, ∑ T ∈ (E \ b).powerset, f (A ∪ T) := by
  rw [← Finset.sum_product']
  symm
  apply Finset.sum_nbij' (fun p => p.1 ∪ p.2) (fun T => (T ∩ b,T \ b))
  · intro p hp
    simp only [mem_product,mem_powerset] at hp
    exact mem_powerset.mpr (union_subset (hp.1.trans inter_subset_left) (hp.2.trans sdiff_subset))
  · intro T hT
    simp only [mem_product,mem_powerset] at *
    exact ⟨inter_subset_inter hT (subset_refl _),sdiff_subset_sdiff hT (subset_refl _)⟩
  · intro p hp
    simp only [mem_product,mem_powerset] at hp
    ext i
    · simp only [mem_inter,mem_union]
      exact ⟨fun h => h.1.resolve_right (fun hi => (mem_sdiff.mp (hp.2 hi)).2 h.2),
        fun h => ⟨.inl h,(mem_inter.mp (hp.1 h)).2⟩⟩
    · simp only [mem_sdiff,mem_union]
      exact ⟨fun h => h.1.resolve_left (fun hi => h.2 (mem_inter.mp (hp.1 hi)).2),
        fun h => ⟨.inr h,(mem_sdiff.mp (hp.2 h)).2⟩⟩
  · intro T _
    ext i
    simp only [mem_union,mem_inter,mem_sdiff]
    tauto
  · intro p _
    rfl

theorem gains_left (C : Finset ι) (hd : ∀ b ∈ L, Disjoint A b)
    (he : ∀ b ∈ L, Disjoint D b) (S T : Finset ι) :
    gains C (A ∪ S) (D ∪ T) L = gains C S T L := by
  induction L with
  | nil => rfl
  | cons b L ih =>
    have ha : (A ∪ S) ∩ b = S ∩ b := by
      rw [union_inter_distrib_right,disjoint_iff_inter_eq_empty.mp (hd _ (by simp)),empty_union]
    have hb : (D ∪ T) ∩ b = T ∩ b := by
      rw [union_inter_distrib_right,disjoint_iff_inter_eq_empty.mp (he _ (by simp)),empty_union]
    rw [gains,gains,ih (fun x hx => hd _ (by simp [hx])) (fun x hx => he _ (by simp [hx]))]
    simp only [singleGain,ha,hb]

theorem pair_weight_split (q : ℝ) (C : Finset ι) (hd : ∀ x ∈ L, Disjoint b x)
    (ha : A ⊆ E ∩ b) (hd' : D ⊆ E ∩ b) (hs : S ⊆ E \ b) (ht : T ⊆ E \ b) :
    pairWeight q C (b::L) (A ∪ S) (D ∪ T) =
      pairWeight q C [b] A D * pairWeight q C L S T := by
  have ha' := ha.trans inter_subset_right
  have hd'' := hd'.trans inter_subset_right
  have hs' : Disjoint S b := disjoint_left.mpr fun _ hi => (mem_sdiff.mp (hs hi)).2
  have ht' : Disjoint T b := disjoint_left.mpr fun _ hi => (mem_sdiff.mp (ht hi)).2
  have hg : singleGain C b (A ∪ S) (D ∪ T) = singleGain C b A D := by
    rw [singleGain,singleGain,union_inter_distrib_right,union_inter_distrib_right,
      disjoint_iff_inter_eq_empty.mp hs',disjoint_iff_inter_eq_empty.mp ht',union_empty,union_empty]
  rw [pairWeight,pairWeight,pairWeight,gains,gains,gains,hg,
    gains_left C (fun x hx => (hd _ hx).mono_left ha') (fun x hx => (hd _ hx).mono_left hd''),
    card_union_of_disjoint (hs'.symm.mono_left ha'),card_union_of_disjoint (ht'.symm.mono_left hd''),
    ← pow_add]
  congr 1
  omega

theorem pair_sum_split (q : ℝ) (C E : Finset ι) (hd : ∀ x ∈ L, Disjoint b x) :
    pairSum q C E (b::L) = pairSum q C (E ∩ b) [b] * pairSum q C (E \ b) L := by
  unfold pairSum
  rw [split_at E b,Finset.sum_mul]
  refine sum_congr rfl fun A ha => ?_
  simp_rw [split_at E b (fun T => pairWeight q C (b::L) _ T)]
  rw [sum_comm,Finset.sum_mul]
  refine sum_congr rfl fun D hd' => ?_
  rw [Finset.mul_sum]
  refine sum_congr rfl fun S hs => ?_
  rw [Finset.mul_sum]
  exact sum_congr rfl fun T ht => pair_weight_split q C hd
    (mem_powerset.mp ha) (mem_powerset.mp hd') (mem_powerset.mp hs) (mem_powerset.mp ht)

end Kpz.ThermalTransport.Difference
