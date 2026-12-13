module

public import Squeezing.GraphEnergyClippedCommon
public import Squeezing.GraphEnergyClippedFlat

@[expose] public section

/-!
# Subtracting the Laplacian symbol

The centered structure factor has zero integral against the Laplacian
symbol. Subtracting a multiple of that symbol before testing allows
flat bands to contribute little or nothing to the energy bound.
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
variable {c b : ℝ}


def connected := ∀ k : Mode Γ, k ≠ 0 → 0 < p.rate k

def offset (c : ℝ) (k : Mode Γ) := if k = 0 then 0 else 1-c*p.rate k

def inverseCost (c : ℝ) := ∑ k, (p.offset c k)^2/p.rate k

def gain (A : Mode Γ → ℝ) (c : ℝ) (k : Mode Γ) :=
  max (p.offset c k*(p.average A-A k)) 0

def gainSum (A : Mode Γ → ℝ) (c : ℝ) := ∑ k, p.gain A c k

def witness (A : Mode Γ → ℝ) (c : ℝ) (k : Mode Γ) :=
  if 0 < p.offset c k*(p.average A-A k) then p.offset c k/p.rate k else 0

theorem inverseCost_nonneg (c : ℝ) : 0 ≤ p.inverseCost c :=
  sum_nonneg fun _ _ => div_nonneg (sq_nonneg _) (p.rate_nonneg _)

theorem gain_nonneg (A : Mode Γ → ℝ) (c : ℝ) : 0 ≤ p.gainSum A c :=
  sum_nonneg fun _ _ => le_max_right _ _

theorem offset_zero (c : ℝ) : p.offset c 0 = 0 := by simp [offset]

theorem offset_min (hc : c ≤ 1) (k : Mode Γ) : -p.rate k ≤ p.offset c k := by
  by_cases hk : k = 0
  · simp [hk,p.rate_zero,p.offset_zero]
  rw [offset,ite_eq_right hk]
  linarith only [mul_le_mul_of_nonneg_right hc (p.rate_nonneg k)]

theorem offset_bound (h₀ : 0 ≤ c) (hc : c ≤ 1) (k : Mode Γ) : |p.offset c k| ≤ 1 := by
  by_cases hk : k = 0
  · simp [hk,p.offset_zero]
  rw [offset,ite_eq_right hk]
  exact abs_le.mpr ⟨by linarith only [mul_le_mul_of_nonneg_right hc (p.rate_nonneg k),p.rate_le k],
    sub_le_self _ (mul_nonneg h₀ (p.rate_nonneg k))⟩

theorem inverseCost_le (h₀ : 0 ≤ c) (hc : c ≤ 1) : p.inverseCost c ≤ p.trace 0 := by
  refine sum_le_sum fun k _ => ?_
  by_cases hk : k = 0
  · simp [hk,p.offset_zero,inverse]
  rw [inverse,ite_eq_right hk,add_zero,←one_div,←sq_abs]
  refine div_le_div_of_nonneg_right ?_ (p.rate_nonneg _)
  simpa only [one_pow] using pow_le_pow_left₀ (abs_nonneg _) (p.offset_bound h₀ hc k) 2

theorem offset_sum (A : Mode Γ → ℝ) (c : ℝ) :
    ∑ k, p.offset c k*(p.average A-A k) =
      ∑ k ∈ univ.erase (0 : Mode Γ), (p.average A-A k) := by
  have hz : ∑ k ∈ univ.erase (0 : Mode Γ), p.rate k * (p.average A-A k) = 0 := by
    rw [sum_erase_eq_sub (mem_univ _),p.rate_zero,zero_mul,sub_zero]
    simp only [mul_sub,sum_sub_distrib,←Finset.sum_mul,p.sum_rate,p.average_eq,sub_self]
  rw [←sum_erase_add _ _ (mem_univ (0:Mode Γ)),offset_zero,zero_mul,add_zero]
  have hu (k : Mode Γ) (hk : k ∈ univ.erase (0:Mode Γ)) :
      p.offset c k * (p.average A-A k) =
        (p.average A-A k) - c*(p.rate k*(p.average A-A k)) := by
    rw [offset,ite_eq_right (mem_erase.mp hk).1]
    ring
  rw [sum_congr rfl hu,sum_sub_distrib,←Finset.mul_sum,hz,mul_zero,sub_zero]

theorem offset_cost (ha : Valid A) (hb : (volume Γ-1)*b = volume Γ/4-A 0) (c : ℝ) :
    volume Γ * (p.average A-b) ≤ 2*p.gainSum A c := by
  rcases le_total (p.average A) b with h|h
  · exact (mul_nonpos_of_nonneg_of_nonpos (vol_pos Γ).le (sub_nonpos.mpr h)).trans
      (mul_nonneg (by norm_num) (p.gain_nonneg A c))
  have hv : (volume Γ-1)*(p.average A-b) ≤ p.gainSum A c := by
    rw [←sum_level ha hb,←p.offset_sum A c]
    exact sum_le_sum fun _ _ => le_max_left _ _
  linarith only [hv,mul_le_mul_of_nonneg_right p.two_le (sub_nonneg.mpr h)]

end Walk


end Squeezing.GraphEnergy.Clipped
