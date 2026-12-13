module

public import Squeezing.GraphEnergyClipped

@[expose] public section

/-!
# Bond averages and their frequency-dependent mixture

A walk is a probability distribution on nonzero displacements.
For each nonconstant frequency the mixture selects bonds in proportion
to their contribution to its Laplacian symbol.
-/

noncomputable section
namespace Squeezing.GraphEnergy.Clipped
open Finset
open scoped ComplexConjugate

variable {Γ : Type} [Fintype Γ] [AddCommGroup Γ]
open scoped Classical
variable {A : Mode Γ → ℝ} {E g μ : ℝ}


structure Walk (Γ : Type) [Fintype Γ] [AddCommGroup Γ] where
  w : Γ → ℝ
  nonneg : ∀ e, 0 ≤ w e
  zero : w 0 = 0
  total : ∑ e, w e = 1

/-- The charge structure factor is nonnegative and has fixed total mass. -/
structure Valid (A : Mode Γ → ℝ) : Prop where
  nonneg : ∀ k, 0 ≤ A k
  total : ∑ k, A k = volume Γ/4

def bond (A : Mode Γ → ℝ) (e : Γ) := (∑ k, step e k * A k) / volume Γ

theorem bond_pair (A : Mode Γ → ℝ) (e : Γ) :
    volume Γ * bond A e = ∑ k, step e k * A k := mul_div_cancel₀ _ (vol_pos Γ).ne'

theorem bond_nonneg (ha : Valid A) (e : Γ) : 0 ≤ bond A e :=
  div_nonneg (sum_nonneg fun k _ => mul_nonneg (step_nonneg _ _) (ha.nonneg k)) (vol_pos Γ).le

theorem bond_le (ha : Valid A) (e : Γ) : bond A e ≤ 1/2 := by
  rw [bond,div_le_iff₀ (vol_pos Γ)]
  refine (sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (step_le e k) (ha.nonneg k)).trans_eq ?_
  rw [←Finset.mul_sum,ha.total]
  ring

namespace Walk
variable (p : Walk Γ)

def rate (k : Mode Γ) := ∑ e, p.w e * step e k

def average (A : Mode Γ → ℝ) := ∑ e, p.w e * bond A e

def mixture (A : Mode Γ → ℝ) (k : Mode Γ) :=
  if p.rate k = 0 then if k = 0 then 0 else 1/2
  else (∑ e, p.w e * step e k * bond A e) / p.rate k

theorem rate_nonneg (k : Mode Γ) : 0 ≤ p.rate k :=
  sum_nonneg fun _ _ => mul_nonneg (p.nonneg _) (step_nonneg _ _)

theorem rate_zero : p.rate 0 = 0 := by simp [rate,step_zero]

theorem rate_le (k : Mode Γ) : p.rate k ≤ 2 := by
  refine (sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (step_le e k) (p.nonneg e)).trans_eq ?_
  rw [←Finset.sum_mul,p.total,one_mul]

theorem average_eq (A : Mode Γ → ℝ) :
    volume Γ * p.average A = ∑ k, p.rate k * A k := by
  have he (e : Γ) : volume Γ * (p.w e*bond A e) =
      ∑ k, p.w e * step e k * A k := by
    rw [mul_left_comm,bond_pair]
    simp only [Finset.mul_sum,mul_assoc]
  rw [average,Finset.mul_sum]
  simp only [he,rate,Finset.sum_mul]
  exact sum_comm

theorem mixture_zero (A : Mode Γ → ℝ) : p.mixture A 0 = 0 := by
  simp [mixture,p.rate_zero]

theorem mixture_eq (A : Mode Γ → ℝ) (k : Mode Γ) :
    p.rate k * p.mixture A k = ∑ e, p.w e * step e k * bond A e := by
  rw [mixture]
  split
  · rename_i h
    rw [h,zero_mul]
    symm
    refine sum_eq_zero fun e _ => ?_
    have he : p.w e * step e k ≤ p.rate k := single_le_sum
      (f:=fun x => p.w x * step x k) (fun _ _ => mul_nonneg (p.nonneg _) (step_nonneg _ _))
      (mem_univ e)
    rw [le_antisymm (he.trans_eq h) (mul_nonneg (p.nonneg _) (step_nonneg _ _)),zero_mul]
  exact mul_div_cancel₀ _ ‹p.rate k ≠ 0›

theorem mixture_le (ha : Valid A) (k : Mode Γ) : p.mixture A k ≤ 1/2 := by
  by_cases h : p.rate k = 0
  · rw [mixture,ite_eq_left h]; split <;> norm_num
  apply le_of_mul_le_mul_left _ (lt_of_le_of_ne (p.rate_nonneg k) (Ne.symm h))
  rw [mixture_eq,rate,Finset.sum_mul]
  exact sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (bond_le ha e)
    (mul_nonneg (p.nonneg _) (step_nonneg _ _))

theorem mixture_ge (ha : Valid A) {a : ℝ} (h : ∀ e, e ≠ 0 → a ≤ bond A e)
    (m : Γ) (hm : m ≠ 0) {k : Mode Γ} (hk : k ≠ 0) : a ≤ p.mixture A k := by
  by_cases hu : p.rate k = 0
  · rw [mixture,ite_eq_left hu,ite_eq_right hk]
    exact (h m hm).trans (bond_le ha m)
  apply le_of_mul_le_mul_left _ (lt_of_le_of_ne (p.rate_nonneg k) (Ne.symm hu))
  rw [mixture_eq,rate,Finset.sum_mul]
  apply sum_le_sum
  intro e _
  by_cases he : e = 0
  · simp [he,p.zero]
  exact mul_le_mul_of_nonneg_left (h e he) (mul_nonneg (p.nonneg _) (step_nonneg _ _))


include p in
theorem nontrivial : Nontrivial Γ := by
  by_contra hn
  have : Subsingleton Γ := not_nontrivial_iff_subsingleton.mp hn
  have he : ∑ e, p.w e = 0 := sum_eq_zero fun e _ => by rw [Subsingleton.elim e 0,p.zero]
  exact one_ne_zero (p.total.symm.trans he)

include p in
theorem two_le : 2 ≤ volume Γ := by
  let _ := p.nontrivial
  unfold volume
  exact_mod_cast Fintype.one_lt_card

include p in
theorem exists_minimum (A : Mode Γ → ℝ) : ∃ m : Γ, m ≠ 0 ∧ ∀ e, e ≠ 0 → bond A m ≤ bond A e := by
  let _ := p.nontrivial
  obtain ⟨v,hv⟩ := exists_ne (0:Γ)
  have hh : (univ.erase (0:Γ)).Nonempty := ⟨v,mem_erase.mpr ⟨hv,mem_univ _⟩⟩
  obtain ⟨m,hm,he⟩ := exists_min_image _ (bond A) hh
  exact ⟨m,(mem_erase.mp hm).1,fun e hn => he e (mem_erase.mpr ⟨hn,mem_univ _⟩)⟩

def excess (A : Mode Γ → ℝ) (k : Mode Γ) := max (p.mixture A k-A k) 0

def deficit (A : Mode Γ → ℝ) := ∑ k, p.excess A k

theorem excess_nonneg (A : Mode Γ → ℝ) (k : Mode Γ) : 0 ≤ p.excess A k := le_max_right _ _

theorem deficit_nonneg (A : Mode Γ → ℝ) : 0 ≤ p.deficit A :=
  sum_nonneg fun k _ => p.excess_nonneg A k

theorem minimum_le {m : Γ} (hm : ∀ e, e ≠ 0 → bond A m ≤ bond A e) :
    bond A m ≤ p.average A := by
  have he : bond A m = ∑ e, p.w e * bond A m := by rw [←sum_mul,p.total,one_mul]
  refine he.trans_le (sum_le_sum fun e _ => ?_)
  by_cases h : e = 0
  · simp [h,p.zero]
  exact mul_le_mul_of_nonneg_left (hm e h) (p.nonneg e)

end Walk


end Squeezing.GraphEnergy.Clipped
