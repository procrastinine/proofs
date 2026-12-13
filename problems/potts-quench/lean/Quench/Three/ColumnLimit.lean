module

public import Quench.Three.MovingAspect
public import Quench.Three.TorusTail
public import Quench.Potts.Columns.Monotone

/-!
# Sharp decay of the spatial partition-function ratio in thermal units
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Potts.Three

open Real Matrix Spectral Spatial

variable {a b t L : ℝ} {ι : Type*} {N : ι → ℕ} {f : Filter ι}

/-- Here L is spatial circumference divided by velocity times inverse temperature. -/
def columnLimit (L : ℝ) := scaledHeat L ^ 2 / scaledHeat (2*L) - 1

theorem torus_ratio (hL : 0 < L) :
    torusLimit (1/L) ^ 2 / torusLimit (1/(2*L)) - 1 = columnLimit L := by
  rw [← torus_inversion hL,← torus_inversion (show 0 < 2*L by positivity),columnLimit,
    scaledHeat,scaledHeat,mul_pow,sq (exp _),← exp_add,
    show -(2*π/15)*L + -(2*π/15)*L = -(2*π/15)*(2*L) by ring,
    mul_div_mul_left _ _ (exp_pos _).ne']

theorem ring_scaled {u : ι → ℝ} (hn : Tendsto N f atTop) (hL : 0 < L)
    (hu : Tendsto (fun i => (N i:ℝ)/u i) f (𝓝 L)) :
    Tendsto (fun i => ring Colour (bulkEnergy Colour) (u i/velocity ell) (N i))
      f (𝓝 (torusLimit L)) := by
  rw [torus_inversion hL]
  apply ring_moving hn (by positivity)
  simpa only [one_div,inv_div] using hu.inv₀ hL.ne'

theorem twice_ratio {u : ι → ℝ} (hu : Tendsto (fun i => (N i:ℝ)/u i) f (𝓝 L)) :
    Tendsto (fun i => ((2*N i:ℕ):ℝ)/u i) f (𝓝 (2*L)) := by
  simpa only [Nat.cast_mul,Nat.cast_ofNat,mul_div_assoc] using hu.const_mul 2

theorem ratio_aspect (e : ℝ) {u : ι → ℝ} (hn : Tendsto N f atTop) (hL : 0 < L)
    (hu : Tendsto (fun i => (N i:ℝ)/u i) f (𝓝 L)) :
    Tendsto (fun i => Spatial.ratio Colour e (u i/velocity ell) (N i)) f (𝓝 (columnLimit L)) := by
  have hl : 0 < 2*L := by positivity
  have h := (((ring_scaled hn hL hu).pow 2).div
    (ring_scaled ((times_atTop (by decide : 0 < 2)).comp hn) hl (twice_ratio hu))
    (torusLimit_pos hl).ne').sub_const 1
  rw [← torus_ratio hL,← torus_inversion hL,← torus_inversion hl]
  exact h.congr fun i => (ratio_shift Colour e (bulkEnergy Colour) _ _).symm

theorem ratio_lead :
    Tendsto (fun L => exp (4*π/15*L) * columnLimit L) atTop (𝓝 4) := by
  have ht : Tendsto (fun L : ℝ => 2*L) atTop atTop := tendsto_id.const_mul_atTop two_pos
  have h₁ := heat_lead.mul (heat_asymptotic.add_const 1)
  have h₂ := (heat_lead.comp ht).div_atTop (tendsto_exp_atTop.comp
    (tendsto_id.const_mul_atTop (show 0 < 4*π/15 by positivity)))
  have h := (h₁.sub h₂).div (heat_asymptotic.comp ht) one_ne_zero
  norm_num at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with L hL
  have he := zero_lt_one.trans_le (scaledHeat_ge (show 0 < 2*L by positivity))
  simp only [Pi.div_apply,Function.comp_apply,columnLimit,
    show 4*π/15*(2*L) = 4*π/15*L + 4*π/15*L by ring,exp_add]
  rw [div_sub_one he.ne',← mul_div_assoc,mul_assoc (exp _) (exp _),mul_div_cancel_left₀ _ (exp_pos _).ne']
  congr 1
  ring

end Quench.Potts.Three
end
