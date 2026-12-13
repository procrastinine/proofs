module

public import Mbl.Heisenberg.Assembly.Partition

/-!
# Reindexing the Hamiltonian

Longitudinal terms are indexed by sites. An exchange belongs to a set
of sites only when both endpoints lie in that set. This convention keeps
the two bonds entering each cut in its local Hamiltonian.
-/

@[expose] public section
noncomputable section

namespace Mbl.Heisenberg.Rotation.Windows

open Finset Matrix Mbl.Memory Mbl.Intervals Mbl.Probability.Front MeasureTheory
open scoped Matrix.Norms.L2Operator

variable {Λ S : Finset ℤ} {b : Grid}

def longitudinal (Λ : Finset ℤ) (ω : Sample) (S : Finset ℤ) : Op Λ :=
  ∑ z ∈ S, ((ω z / 2 : ℝ) : ℂ) • Z Λ z

def exchanges (Λ : Finset ℤ) (S : Finset ℤ) : Op Λ :=
  ∑ z ∈ edges S, exchange Λ z

lemma field_sum (Λ : Finset ℤ) (W : ℝ) (ω : Sample) :
    realDiag (energy Λ W ω) = ∑ z ∈ Λ, ((W * ω z / 2 : ℝ) : ℂ) • Z Λ z := by
  have h := H_split Λ W ω
  rw [H,sum_add_distrib,add_comm,bonds] at h
  exact (add_right_cancel h).symm

lemma embed_energy (h : S ⊆ Λ) (ω : Sample) :
    embed h (realDiag (energy S 1 ω)) = longitudinal Λ ω S := by
  rw [field_sum,map_sum,longitudinal]
  refine sum_congr rfl fun i hi => ?_
  rw [map_smul,embed_Z h hi,one_mul]

lemma embed_bonds (h : S ⊆ Λ) : embed h (bonds S) = exchanges Λ S := by
  rw [bonds,map_sum,exchanges,edges,sum_filter]
  refine sum_congr rfl fun i hi => ?_
  by_cases hj : i+1 ∈ S
  · rw [ite_eq_left hj,embed_exchange h hi hj]
  · rw [ite_eq_right hj,exchange,dite_eq_right (fun h => hj h.2),map_zero]

lemma normalized_H (Λ : Finset ℤ) {W : ℝ} (hW : W ≠ 0) (ω : Sample) :
    W⁻¹ • H Λ W ω = longitudinal Λ ω Λ + W⁻¹ • exchanges Λ Λ := by
  have hb : bonds Λ = exchanges Λ Λ := by
    simpa using embed_bonds (Subset.refl Λ)
  rw [H_split,smul_add,hb,field_sum,Finset.smul_sum,longitudinal]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [← Complex.coe_smul,smul_smul,← Complex.ofReal_mul,← mul_div_assoc,inv_mul_cancel_left₀ hW]

lemma longitudinal_support (Λ S : Finset ℤ) (ω : Sample) :
    Supported S (longitudinal Λ ω S) :=
  Supported.sum _ fun i hi => ((Z_supported _ i).mono (singleton_subset_iff.mpr hi)).smul _

lemma exchanges_support (Λ S : Finset ℤ) : Supported S (exchanges Λ S) := by
  apply Supported.sum
  intro i hi
  obtain ⟨hi,hj⟩ := mem_filter.mp hi
  exact (exchange_supported Λ i).mono (insert_subset hi (singleton_subset_iff.mpr hj))

lemma longitudinal_commute {U : Op Λ} (ω : Sample)
    (h : ∀ z ∈ S, Commute U (Z Λ z)) : Commute U (longitudinal Λ ω S) :=
  Commute.sum_right _ _ _ fun i hi => (h i hi).smul_right _

variable (w : Windows b) (σ : w.Choice) (W : ℝ) (ω : Sample)

def freeTerm (k : ℤ) := longitudinal b.volume ω (w.free σ k) +
  W⁻¹ • exchanges b.volume (w.free σ k)

def cutTerm (k : ℤ) := longitudinal b.volume ω (w.cutSites σ k) +
  W⁻¹ • exchanges b.volume (w.strip σ k)

lemma freeTerm_support (k : ℤ) :
    Supported (w.free σ k) (w.freeTerm σ W ω k) := by
  rw [freeTerm,← Complex.coe_smul]
  exact (longitudinal_support _ _ _).add ((exchanges_support _ _).smul _)

lemma cutTerm_support (k : ℤ) (hk : k ∈ b.cells) :
    Supported (b.span k k) (w.cutTerm σ W ω k) := by
  rw [cutTerm,← Complex.coe_smul,strip,cutSites]
  split
  · exact ((longitudinal_support _ _ _).mono
      ((w.cut k _).sites_sub.trans (w.cut_strip k hk _))).add
        (((exchanges_support _ _).mono (w.cut_strip k hk _)).smul _)
  · exact ((longitudinal_support _ _ _).mono (empty_subset _)).add
      (((exchanges_support _ _).mono (empty_subset _)).smul _)

lemma cutTerm_eq (k : ℤ) (hk : k ∈ b.cells) (h : k < b.n) :
    w.cutTerm σ W ω k = embed (w.cut_volume k hk (σ k))
      ((w.cut k (σ k)).longitudinal ω + W⁻¹ • bonds (w.cut k (σ k)).strip) := by
  rw [cutTerm,cutSites,strip,ite_eq_left h,ite_eq_left h,map_add,Cut.longitudinal,
    embed_trans,embed_energy,embed_smul_real,embed_bonds]

lemma before (hW : W ≠ 0) :
    W⁻¹ • H b.volume W ω = ∑ k ∈ b.cells, (w.freeTerm σ W ω k + w.cutTerm σ W ω k) := by
  rw [normalized_H b.volume hW ω,longitudinal,exchanges,w.sum_old σ,w.sum_edges σ,
    Finset.smul_sum,← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  rw [smul_add,freeTerm,cutTerm,longitudinal,longitudinal,exchanges,exchanges]
  abel

lemma redistribute :
    ∑ k ∈ b.cells, (w.freeTerm σ W ω k + longitudinal b.volume ω (w.cutSites σ k)) =
      ∑ k ∈ b.cells, (longitudinal b.volume ω (w.interior σ k) +
        longitudinal b.volume ω (w.middle k (σ k)) + W⁻¹ • exchanges b.volume (w.free σ k)) := by
  have h := (w.sum_old σ (fun z => ((ω z / 2 : ℝ) : ℂ) • Z b.volume z)).symm.trans
    (w.sum_new σ _)
  simp only [sum_add_distrib] at h
  simp only [freeTerm,longitudinal,sum_add_distrib]
  rw [← h]
  abel

end Mbl.Heisenberg.Rotation.Windows
