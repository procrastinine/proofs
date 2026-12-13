module

public import Squeezing.TiltedSpinDimerPair

@[expose] public section

/-!
# Quantitative monotonicity of the dimer response

For a unit field variable x, the magnetization per site is the ratio
of sinh x to the cell partition function. When the total Boltzmann
weight of the two zero-charge levels is below four, this response
divided by x decreases even after adding a positive quadratic term.
-/

noncomputable section
namespace Squeezing.TiltedSpin

open ChainOperators Conjecture GuardHilbert HybridCasimir HybridGibbs
open Mixed MixedNoise GraphEnergy.Thermal ProductEnergy ProductEnergy.Collective
open GibbsSymmetry TowerIdentity
open Velocity hiding rms
open GraphCost hiding initial
open Finset
open Complex (I)
open scoped InnerProductSpace

variable {N k l : ℕ} {K T U V σ : Op N} {β J m A a p : ℝ}

namespace Dimer
variable {u d h x y κ : ℝ}

def response (d x : ℝ) := Real.sinh x / cell d x
def numerator (d x : ℝ) :=
  d*(x*Real.cosh x - Real.sinh x) + 2*(x - Real.sinh x*Real.cosh x)
def gain (d u : ℝ) := (4-d)/(6*cell d u^2)
def slope (d u x : ℝ) := response d x / x + gain d u * x^2

theorem cell_pos (hd : 0 < d) (x : ℝ) : 0 < cell d x := by
  have := Real.cosh_pos x
  unfold cell
  positivity

theorem response_pos (hd : 0 < d) (hx : 0 < x) : 0 < response d x :=
  div_pos (Real.sinh_pos_iff.mpr hx) (cell_pos hd _)

theorem response_lt (hd : 0 < d) (x : ℝ) : response d x < 1/2 := by
  rw [response,div_lt_iff₀ (cell_pos hd _),cell]
  linarith only [hd,Real.sinh_lt_cosh x]

theorem gain_pos (hd : 0 < d) (hc : d < 4) (u : ℝ) : 0 < gain d u :=
  div_pos (sub_pos.mpr hc) (mul_pos (by norm_num) (sq_pos_of_pos (cell_pos hd _)))

theorem numerator_bound (hc : d < 4) (hx : 0 < x) :
    numerator d x < -(4-d)*x^3/3 := by
  let f (s : ℝ) := numerator d s + (4-d)*s^3/3
  have hh (s : ℝ) : HasDerivAt f
      ((s-Real.sinh s) * ((4-d)*s + 4*Real.sinh s)) s := by
    have hi := hasDerivAt_id' s
    have hs := Real.hasDerivAt_sinh s
    have hq := Real.hasDerivAt_cosh s
    convert! ((((hi.mul hq).sub hs).const_mul d).add
      ((hi.sub (hs.mul hq)).const_mul 2)).add (((hi.pow 3).const_mul (4-d)).div_const 3)
      using 1
    norm_num
    linear_combination 2 * Real.cosh_sq_sub_sinh_sq s
  have ha : StrictAntiOn f (Set.Ici 0) := by
    apply strictAntiOn_of_deriv_neg (convex_Ici _)
    · exact fun s _ => (hh s).continuousAt.continuousWithinAt
    intro s hs
    rw [interior_Ici,Set.mem_Ioi] at hs
    rw [(hh s).deriv]
    exact mul_neg_of_neg_of_pos (sub_neg.mpr (Real.self_lt_sinh_iff.mpr hs))
      (add_pos (mul_pos (sub_pos.mpr hc) hs) (mul_pos (by norm_num) (Real.sinh_pos_iff.mpr hs)))
  have ht := ha (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx.le) hx
  have h0 : f 0 = 0 := by simp [f,numerator]
  rw [h0] at ht
  unfold f at ht
  linarith only [ht]

theorem slope_derivative (hd : 0 < d) (u : ℝ) (hx : 0 < x) :
    HasDerivAt (slope d u)
      (numerator d x/(x*cell d x)^2 + gain d u * (2*x)) x := by
  have hi := hasDerivAt_id' x
  have he : HasDerivAt (cell d) (2*Real.sinh x) x :=
    ((Real.hasDerivAt_cosh x).const_mul 2).const_add d
  have ht : slope d u = fun t => Real.sinh t / (t * cell d t) + gain d u*t^2 := by
    funext t
    rw [slope,response]
    ring
  rw [ht]
  convert! ((Real.hasDerivAt_sinh x).div (hi.mul he) (mul_pos hx (cell_pos hd x)).ne').add
    ((hi.pow 2).const_mul (gain d u)) using 1
  norm_num
  congr 2
  unfold numerator cell
  linear_combination -2*x*Real.cosh_sq_sub_sinh_sq x

theorem slope_drop (hd : 0 < d) (hc : d < 4) (hu : 0 < u) :
    StrictAntiOn (slope d u) (Set.Ioc 0 u) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioc _ _)
  · exact fun s hs => (slope_derivative hd u hs.1).continuousAt.continuousWithinAt
  intro s hs
  have hi : s ∈ Set.Ioc 0 u := interior_subset hs
  have hp := hi.1
  have he : cell d s ≤ cell d u :=
    add_le_add_right (mul_le_mul_of_nonneg_left
      (Real.cosh_strictMonoOn.monotoneOn hp.le hu.le hi.2) (by norm_num : (0:ℝ) ≤ 2)) _
  have hq := cell_pos hd s
  have hv := cell_pos hd u
  have hb := gain_pos hd hc u
  rw [(slope_derivative hd u hp).deriv,←lt_neg_iff_add_neg,div_lt_iff₀ (by positivity)]
  refine (numerator_bound hc hp).trans_le ?_
  have hh : -(4-d)*s^3/3 = -(gain d u * (2*s)) * (s*cell d u)^2 := by
    rw [gain]
    field_simp
    ring
  rw [hh]
  apply mul_le_mul_of_nonpos_left _ (neg_nonpos.mpr (by positivity))
  gcongr

end Dimer

end Squeezing.TiltedSpin
