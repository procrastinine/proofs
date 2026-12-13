module

public import Squeezing.GraphEnergyClippedCoercive

@[expose] public section

/-!
# Flat structure on the exchange ground space

For a connected walk zero singlet cost forces every nonconstant
frequency to have the same intensity. The complete walk lets us apply
this observation also to fully symmetric inputs on a disconnected graph.
-/

noncomputable section
namespace Squeezing.GraphEnergy.Clipped
open Finset
open scoped ComplexConjugate

variable {Γ : Type} [Fintype Γ] [AddCommGroup Γ]
open scoped Classical
variable {A : Mode Γ → ℝ} {E g μ : ℝ}
namespace Walk
variable (p : Walk Γ)


theorem sum_rate : ∑ k, p.rate k = volume Γ := by
  rw [show (∑ k, p.rate k) = ∑ k, ∑ e, p.w e * step e k by rfl,sum_comm,
    ←one_mul (volume Γ),←p.total,Finset.sum_mul]
  refine sum_congr rfl fun e _ => ?_
  rw [←Finset.mul_sum]
  by_cases he : e = 0
  · simp [he,p.zero]
  rw [sum_step he]

theorem flat (z : p.Estimate A 0) (hc : ∀ k : Mode Γ, k ≠ 0 → 0 < p.rate k) :
    ∀ k : Mode Γ, k ≠ 0 → A k = p.average A := by
  have hd := p.clipped z (le_rfl : (0:ℝ) ≤ 0) (fun k hk => by simpa using hc k hk)
  simp only [zero_mul,Real.sqrt_zero,mul_zero,zero_div,add_zero] at hd
  have hh (k : Mode Γ) (hk : k ≠ 0) : p.average A ≤ A k := by
    have hu := single_le_sum (f:=fun k => max (p.average A-A k) 0)
      (fun _ _ => le_max_right _ _) (mem_erase.mpr ⟨hk,mem_univ k⟩)
    have hv := p.common_gap z.toValid le_rfl
    exact sub_nonpos.mp ((le_max_left _ _).trans (hu.trans (hv.trans (by linarith only [hd]))))
  have hp (k : Mode Γ) : 0 ≤ p.rate k * (A k - p.average A) := by
    by_cases hk : k = 0
    · simp [hk,p.rate_zero]
    exact mul_nonneg (p.rate_nonneg _) (sub_nonneg.mpr (hh k hk))
  have ht : ∑ k, p.rate k * (A k-p.average A) = 0 := by
    simp only [mul_sub,sum_sub_distrib,←sum_mul,p.sum_rate,p.average_eq,sub_self]
  intro k hk
  have hv := (single_le_sum (f:=fun k => p.rate k * (A k-p.average A))
    (fun k _ => hp k) (mem_univ k)).trans_eq ht
  exact le_antisymm (sub_nonpos.mp (nonpos_of_mul_nonpos_right hv (hc k hk))) (hh k hk)

theorem flat_average {b : ℝ} (ha : ∀ k : Mode Γ, k ≠ 0 → A k = b) :
    p.average A = b := by
  apply mul_left_cancel₀ (vol_pos Γ).ne'
  rw [p.average_eq,←p.sum_rate,sum_mul]
  apply sum_congr rfl
  intro k _
  by_cases hk : k = 0
  · simp [hk,p.rate_zero]
  rw [ha k hk]

theorem flat_mass {b : ℝ} (hv : Valid A) (ha : ∀ k : Mode Γ, k ≠ 0 → A k = b) :
    (volume Γ-1)*b = volume Γ/4-A 0 := by
  have h : ∑ k ∈ univ.erase (0 : Mode Γ), A k = ∑ _k ∈ univ.erase (0 : Mode Γ), b :=
    sum_congr rfl fun k hk => ha k (mem_erase.mp hk).1
  rw [sum_const,nsmul_eq_mul,card_erase_of_mem (mem_univ _),card_univ,AddChar.card_eq,
    Nat.cast_sub (Nat.succ_le_of_lt Fintype.card_pos),Nat.cast_one,
    sum_erase_eq_sub (mem_univ _),hv.total] at h
  exact h.symm

def full : Walk Γ where
  w e := if e = 0 then 0 else (volume Γ-1)⁻¹
  nonneg e := by
    split
    · exact le_rfl
    exact inv_nonneg.mpr (by linarith only [p.two_le])
  zero := by simp
  total := by
    have hn : volume Γ-1 ≠ 0 := by linarith only [p.two_le]
    have he (e : Γ) : (if e = 0 then 0 else (volume Γ-1)⁻¹) =
        (volume Γ-1)⁻¹ - (if e = 0 then (volume Γ-1)⁻¹ else 0) := by split <;> simp
    simp only [he,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,sum_ite_eq',
      mem_univ,ite_true]
    change volume Γ * _ - _ = 1
    rw [←sub_one_mul,mul_inv_cancel₀ hn]

theorem full_rate (k : Mode Γ) (hk : k ≠ 0) : 0 < p.full.rate k := by
  have he : ∑ e, step e k = volume Γ := by
    have h : ∑ e, (k e).re = 0 := by rw [←Complex.re_sum,AddChar.sum_eq_ite,ite_eq_right hk];rfl
    simp [step,sum_sub_distrib,h,volume]
  have hf (e : Γ) : p.full.w e * step e k = (volume Γ-1)⁻¹ * step e k := by
    by_cases hu : e = 0
    · simp [hu,zero_step]
    simp [full,hu]
  simp only [rate,hf,←Finset.mul_sum,he]
  exact mul_pos (inv_pos.mpr (by linarith only [p.two_le])) (vol_pos Γ)

end Walk


end Squeezing.GraphEnergy.Clipped
