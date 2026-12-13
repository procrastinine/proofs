module

public import Squeezing.MixedNoiseCentered

@[expose] public section

/-!
# A readout that detects all vanishing costs

In the transverse covariance with entries $V,B,1$ the normalized
direction $Y-BZ$ has cost $J=(V-B^2)/(p^2(1+B^2))$. Every readout
costs at least $J/(1+p^2J)$, so $J$ gives the leading term whenever
squeezing scales. The statement includes states whose mean spin is
small but nonzero.
-/

noncomputable section
namespace Squeezing.MixedNoise

open ChainOperators Mixed CollectiveTraces
open scoped NNReal

variable {N : ℕ} {ρ : Op N} {q : ℝ}

def spinDet (ρ : Op N) := secondY ρ - cross ρ ^ 2

def trialCost (ρ : Op N) := spinDet ρ / (magnetization ρ^2 * (1+cross ρ^2))

namespace Centered

theorem det_lower (h : Centered ρ) : magnetization ρ^2 ≤ spinDet ρ :=
  uncertainty h.size h.positive h.axial

theorem det_nonnegative (h : Centered ρ) : 0 ≤ spinDet ρ :=
  (sq_nonneg _).trans h.det_lower

theorem trial_nonnegative (h : Centered ρ) : 0 ≤ trialCost ρ :=
  div_nonneg h.det_nonnegative (by positivity)

theorem trial_identity (hp : magnetization ρ ≠ 0) :
    trialCost ρ * (magnetization ρ^2 * (1+cross ρ^2)) = spinDet ρ := by
  rw [trialCost,div_mul_cancel₀ _ (by positivity)]

theorem trial (h : Centered ρ) (hp : magnetization ρ ≠ 0) : Witness ρ (trialCost ρ) := by
  let g := cross ρ
  rw [h.plane]
  refine ⟨hp,unitScale g,-g*unitScale g,scale_unit g,le_of_eq ?_⟩
  have ha := axis_value (secondY ρ-1) g
  rw [show 1+(secondY ρ-1) = secondY ρ by ring] at ha
  unfold g at *
  rw [ha,trialCost,spinDet]
  field_simp

theorem lower (h : Centered ρ) (hw : Witness ρ q) :
    trialCost ρ/(1+magnetization ρ^2*trialCost ρ) ≤ q := by
  obtain ⟨hp,u,v,he,hr⟩ := h.plane.mp hw
  have ht := h.trial_nonnegative
  have hy := (density_bounds h.size h.positive h.trace).2.2.2.1
  have hs := determinant_inequality (B:=cross ρ) (V:=secondY ρ) he
  have hf := hs.trans (mul_le_mul_of_nonneg_left hr (by positivity))
  rw [div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ (show 0 < magnetization ρ^2 * (1+cross ρ^2) by positivity)
  have hi := trial_identity hp
  unfold spinDet at hi
  linear_combination hf + (1-q*magnetization ρ^2)*hi

theorem witness_nonnegative (h : Centered ρ) (hw : Witness ρ q) : 0 ≤ q := by
  have ht := h.trial_nonnegative
  exact le_trans (by positivity) (h.lower hw)

theorem near_trial (h : Centered ρ) (hw : Witness ρ q) (hq : q ≤ 1/2) :
    trialCost ρ ≤ 2*q := by
  have hl := h.lower hw
  have ht := h.trial_nonnegative
  have hn := h.witness_nonnegative hw
  rw [div_le_iff₀ (by positivity)] at hl
  linear_combination 2*hl + 2*trialCost ρ*hq + 2*q*trialCost ρ*h.contrast

theorem cost_bounds (h : Centered ρ) (hp : magnetization ρ ≠ 0) :
    trialCost ρ/(1+magnetization ρ^2*trialCost ρ) ≤ cost ρ ∧ cost ρ ≤ trialCost ρ := by
  have hl : ∀ q ∈ {q | Witness ρ q}, trialCost ρ/(1+magnetization ρ^2*trialCost ρ) ≤ q :=
    fun _ hq => h.lower hq
  exact ⟨le_csInf ⟨_,h.trial hp⟩ hl,csInf_le ⟨_,hl⟩ (h.trial hp)⟩

theorem pullback (h : Centered ρ) (d : ℝ≥0) (hw : Witness (common d ρ) q) :
    Witness ρ q := by
  have hq := (h.rotate d).witness_nonnegative hw
  obtain ⟨hp,u,v,he,ha⟩ := (h.rotate d).plane.mp hw
  rw [average_magnetization h.y] at hp
  rw [average_magnetization h.y,average_cross,average_secondY,←attenuation_sq (d:ℝ)] at ha
  have hr : 0 < attenuation d := Real.exp_pos _
  obtain ⟨L,hL,hL',hu⟩ := normalize_direction hr (attenuation_le_one d.2)
    (show v^2+u^2 = 1 by rw [add_comm,he])
  rw [h.plane]
  refine ⟨right_ne_zero_of_mul hp,attenuation d*u/L,v/L,by rw [add_comm,hu],?_⟩
  have hX := (density_bounds h.size h.positive h.trace).2.1
  have hY := (density_bounds h.size h.positive h.trace).2.2.2.1
  have hX' : 0 ≤ secondX ρ := le_trans (by positivity) hX
  have hx : 0 ≤ 1-Real.exp (-(2*(d:ℝ))) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by have hd : 0 ≤ (d:ℝ) := d.2; linarith))
  calc
    _ = (secondY ρ*(attenuation d*u)^2 + 2*cross ρ*(attenuation d*u)*v + v^2)/L^2 := by
      field_simp
    _ ≤ _ := by
      rw [div_le_iff₀ (by positivity)]
      linear_combination ha + (q*magnetization ρ^2)*hL' +
        (u^2*(1-attenuation d^2)^2/2)*hY + (u^2*(1-Real.exp (-(2*(d:ℝ))))/2)*hX'

end Centered

end Squeezing.MixedNoise
