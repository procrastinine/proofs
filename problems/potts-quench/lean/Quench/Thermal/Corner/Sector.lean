module

public import Quench.Thermal.Corner.Continuation
public import Quench.Thermal.Corner.Gain

/-!
# Positivity of the two allowed phases throughout a short interval of exponents
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Thermal.Corner

open Complex Metric MeasureTheory
open scoped Real
open Potts.HarmonicBox

variable {δ ε s p u R c y : ℝ} {z : ℂ} {K : ℂ → ℂ} {H : ℝ → ℝ}

open Quench.Tower

variable {τ : Measure Transfer} {o : Offsets} {F : ℕ → ℝ → ℂ → ℂ} {b t : ℝ}

/-- Both translated phases have positive real part if
the interval of powers is short enough. -/
theorem common_phase (o : Offsets) (ha : 4*o.α < p) (hb : s < 4*o.β)
    (hp : p ≤ s) (hd : s-p < 4*(o.β-o.α)-2) :
    ∃ t ∈ Set.Icc (1/2:ℝ) (3/2), ∃ c : ℝ, 0 < c ∧
      ∀ v ∈ Set.Icc p s, ∀ x ∈ ({2*o.α,2*o.β} : Set ℝ),
        c ≤ (cis (π/2*v) * cis (-π*t) * cis (-π*x)).re := by
  have hi : max (1/2:ℝ) (s/2-2*o.β+3/2) < min (3/2) (p/2-2*o.α+1/2) := by
    simp only [max_lt_iff,lt_min_iff]
    exact ⟨⟨by norm_num,by linarith⟩,by linarith,by linarith⟩
  obtain ⟨t,ht,ht'⟩ := exists_between hi
  obtain ⟨ht₀,ht₁⟩ := max_lt_iff.mp ht
  obtain ⟨ht₂,ht₃⟩ := lt_min_iff.mp ht'
  let d := max (t+2*o.α-p/2) (s/2-t-2*o.β+2)
  have hd' : d < 1/2 := max_lt_iff.mpr ⟨by linarith,by linarith⟩
  have hd₀ : t+2*o.α-p/2 ≤ d := le_max_left _ _
  have hd₁ : s/2-t-2*o.β+2 ≤ d := le_max_right _ _
  have hd₂ : 0 ≤ d := by linarith [o.upper,o.positive]
  have hπ := Real.pi_pos
  have hδ : π*d < π/2 := by nlinarith
  have h₀ : 0 ≤ π*d := mul_nonneg hπ.le hd₂
  have bound (a : ℝ) (ha : -d ≤ a) (ha' : a ≤ d) :
      Real.cos (π*d) ≤ Real.cos (π*a) := by
    rw [← Real.cos_abs (π*a)]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith)
      (abs_le.mpr ⟨by nlinarith,by nlinarith⟩)
  refine ⟨t,⟨ht₀.le,ht₂.le⟩,Real.cos (π*d),
    Real.cos_pos_of_mem_Ioo ⟨by linarith,hδ⟩,?_⟩
  intro v hv x hx
  rw [cis_add,cis_add,cis_re]
  rcases hx with hx|hx
  · change x = 2*o.α at hx
    rw [hx,show π/2*v + -π*t + -π*(2*o.α) = π*(v/2-t-2*o.α) by ring]
    exact bound _ (by linarith [hv.1]) (by linarith [hv.2,o.upper,o.positive])
  change x = 2*o.β at hx
  rw [hx,← Real.cos_add_two_pi (π/2*v + -π*t + -π*(2*o.β)),show π/2*v + -π*t + -π*(2*o.β) + 2*π =
    π*(v/2-t-2*o.β+2) by ring]
  exact bound _ (by linarith [hv.1,o.upper,o.positive]) (by linarith [hv.2])

theorem wave_phase {x : ℝ} {a : Transfer} (h : ClassAt x a) (y : ℝ) :
    transferWave π (translate π y) a = cis (-π*x) * ↑(transferHeat y a) := by
  rw [h.phase,show π+π = 0 + 2*π by ring,transferWave_period,cis,transferHeat,decay,
    ofReal_exp,transferWave,ofReal_zero,zero_mul,zero_mul,add_zero,ofReal_mul,ofReal_mul,
    ofReal_neg,ofReal_neg,show -(↑x * (π * I)) = -(π:ℂ) * x * I by ring]

theorem sector (F : ℕ → ℝ → ℂ → ℂ) (h : TransferGrowth τ b) (ho : TwoOffsets τ o)
    (ht : ∀ v ∈ Set.Icc p s, ∀ x ∈ ({2*o.α,2*o.β} : Set ℝ),
        c ≤ (cis (π/2*v) * cis (-π*t) * cis (-π*x)).re) :
    Sector (phased F τ t) (total τ) p s c := by
  intro y hy v hv
  have hj : Integrable (transferWave π (translate π y)) τ := by
    refine (h.integrable y hy).mono' (transferWave_measurable _ _).aestronglyMeasurable
      (ae_of_all _ fun a => ?_)
    rw [transferWave_norm,translate_re,ofReal_re]
  rw [phased,rotated,ite_eq_left (by simpa using hy),turn_imaginary,spatial,← mul_assoc,
    ← integral_const_mul,total,← integral_const_mul]
  refine le_trans ?_ (integral_re (hj.const_mul (cis (π/2*v) * cis (-π*t)))).le
  refine integral_mono_ae ((h.integrable y hy).const_mul _) (hj.const_mul _).re ?_
  filter_upwards [ho] with a ha
  obtain ⟨x,hx,hx'⟩ : ∃ x ∈ ({2*o.α,2*o.β} : Set ℝ), ClassAt x a := by
    rcases ha.2 with ha|ha
    · exact ⟨_,Set.mem_insert _ _,ha⟩
    exact ⟨_,Set.mem_insert_of_mem _ (Set.mem_singleton _),ha⟩
  change _ ≤ (cis (π/2*v) * cis (-π*t) * transferWave π (translate π y) a).re
  rw [wave_phase hx',← mul_assoc,mul_re,ofReal_re,ofReal_im,mul_zero,sub_zero]
  exact mul_le_mul_of_nonneg_right (ht v hv x hx) (decay_pos _ _).le

end Quench.Thermal.Corner
end
