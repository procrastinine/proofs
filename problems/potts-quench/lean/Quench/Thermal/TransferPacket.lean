module

public import Quench.Thermal.Expansion

/-!
# Angular packets in a positive transfer expansion

The integer angular frequency is tested by a smooth packet. Both
the transfer integral and its variation in spatial separation are
controlled uniformly on compact subsets of the positive half-line.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set Topology Complex
open scoped Real ContDiff

namespace Quench.Thermal

def transferProbe (r : ℝ) (g : ℝ → ℝ) (p : Transfer) :=
  packet g p.2 * ↑(transferHeat r p)

def testedTransfer (τ : Measure Transfer) (r : ℝ) (g : ℝ → ℝ) :=
  ∫ θ : ℝ, spatial τ θ r * (g θ:ℂ)

variable {ν : ℕ → Measure Lab} {σ : ℕ → ℝ → FiniteMeasure ℝ}
    {N : ℕ → ℝ} {A c b r s t : ℝ} {ρ : ℕ → Measure Transfer} {τ : Measure Transfer}
    {g : ℝ → ℝ}

theorem transferProbe_continuous (r : ℝ) (hc : Continuous g) (hk : HasCompactSupport g) :
    Continuous (transferProbe r g) :=
  ((packet_continuous hc hk).comp ((show Continuous (fun l : ℤ => (l:ℝ)) from
    continuous_of_discreteTopology).comp continuous_snd)).mul
    (continuous_ofReal.comp (transferHeat_positive r).continuous)

theorem transferProbe_controlled (hr : s < r) (hs : ContDiff ℝ ∞ g)
    (hk : HasCompactSupport g) : Controlled (attenuate 0 (transferHeat s)) (transferProbe r g) := by
  obtain ⟨C,hC,hb⟩ := packet_linear hs hk
  refine ⟨transferProbe_continuous _ hs.continuous hk,C*(1+(-s- -r)⁻¹),fun p => ?_⟩
  have hp := (transferHeat_positive r).pos p
  rw [transferProbe,norm_mul,norm_real,Real.norm_of_nonneg hp.le,attenuate,
    Prod.dist_eq,NNReal.dist_eq,Int.dist_eq,Prod.fst_zero,Prod.snd_zero]
  simp only [NNReal.coe_zero,Int.cast_zero,sub_zero,abs_of_nonneg p.1.coe_nonneg]
  rw [max_comm]
  exact two_axis_bound (abs_nonneg (p.2:ℝ)) p.1.coe_nonneg (norm_nonneg _) hp.le
    (hb _) le_rfl (neg_lt_neg hr)

theorem transferWave_factor (r θ : ℝ) (p : Transfer) :
    transferWave θ r p = wave p.2 θ * ↑(transferHeat r p) := by
  rw [transferWave,wave,transferHeat,decay,ofReal_exp,← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem testedTransfer_eq [SFinite τ] (hi : Integrable (transferHeat r) τ)
    (hc : Continuous g) (hk : HasCompactSupport g) :
    testedTransfer τ r g = ∫ p, transferProbe r g p ∂τ := by
  let F (p : Transfer) (θ : ℝ) := transferWave θ r p * (g θ:ℂ)
  have hj := hc.integrable_of_hasCompactSupport (μ := volume) hk
  have hm : Integrable (Function.uncurry F) (τ.prod volume) := by
    refine (hi.mul_prod hj.norm).mono' (by
      apply Measurable.aestronglyMeasurable
      unfold Function.uncurry F transferWave
      fun_prop) (ae_of_all _ fun q => ?_)
    simp only [Function.uncurry,F,norm_mul,transferWave_norm,ofReal_re,norm_real]
    exact le_rfl
  have he (p : Transfer) : (∫ θ, F p θ) = transferProbe r g p := by
    simp only [F,transferWave_factor,mul_right_comm (wave _ _) (↑(transferHeat _ _):ℂ),
      integral_mul_const]
    rfl
  have hf := integral_integral_swap hm
  simp only [he,F,integral_mul_const] at hf
  exact hf.symm

theorem transferProbe_integrable (hi : Integrable (transferHeat r) τ)
    (hs : ContDiff ℝ ∞ g) (hk : HasCompactSupport g) :
    Integrable (transferProbe r g) τ := by
  obtain ⟨C,_,hb⟩ := packet_linear hs hk
  refine (hi.const_mul C).mono' (transferProbe_continuous _ hs.continuous hk).aestronglyMeasurable
    (ae_of_all _ fun p => ?_)
  have hp := (transferHeat_positive r).pos p
  rw [transferProbe,norm_mul,norm_real,Real.norm_of_nonneg hp.le]
  exact mul_le_mul_of_nonneg_right
    ((le_mul_of_one_le_right (norm_nonneg _) (le_add_of_nonneg_right (abs_nonneg _))).trans
      (hb _)) hp.le

theorem transferHeat_variation (hr : 0 < r) (hs : r/2 ≤ s) (ht : s ≤ r) (p : Transfer) :
    transferHeat s p - transferHeat r p ≤
      (r-s) * (1+(-(r/4)- -(r/2))⁻¹) * transferHeat (r/4) p := by
  have he : transferHeat r p = transferHeat s p * Real.exp (-((r-s)*p.1)) := by
    unfold transferHeat decay
    rw [← Real.exp_add]
    ring_nf
  have hh := damped_linear (show -(r/2) < -(r/4) by linarith) p.1.coe_nonneg
  rw [he,mul_assoc]
  refine le_trans (b := (r-s)*(transferHeat s p*p.1)) ?_
    (mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr ht))
  · have hi := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-((r-s)*p.1)))
      ((transferHeat_positive s).pos p).le
    linarith
  exact (mul_le_mul (transferHeat_anti hs p) (le_add_of_nonneg_left zero_le_one)
    p.1.coe_nonneg ((transferHeat_positive _).pos p).le).trans hh

theorem transferProbe_error (hr : 0 < r) (hs : r/2 ≤ s) (ht : s ≤ r)
    {C : ℝ} (hC : ∀ u, ‖packet g u‖ * (1+|u|) ≤ C) (p : Transfer) :
    ‖transferProbe s g p - transferProbe r g p‖ ≤
      C * ((r-s) * (1+(-(r/4)- -(r/2))⁻¹)) * transferHeat (r/4) p := by
  rw [transferProbe,transferProbe,← mul_sub,← ofReal_sub,norm_mul,norm_real,
    Real.norm_of_nonneg (sub_nonneg.mpr (transferHeat_anti ht p)),mul_assoc C]
  have hp := (le_mul_of_one_le_right (norm_nonneg _) (le_add_of_nonneg_right (abs_nonneg _))).trans
      (hC p.2)
  exact mul_le_mul hp (transferHeat_variation hr hs ht p) (sub_nonneg.mpr (transferHeat_anti ht _))
    ((norm_nonneg _).trans hp)

end Quench.Thermal
end
