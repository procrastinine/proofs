module

public import Squeezing.TiltedSpinDimerSlope

@[expose] public section

/-!
# A uniform pressure gap for interacting dimers

The spin susceptibility of a single dimer fixes the onset of order.
On the ordered side one can add a positive multiple of the square of
the change in the squared radius without moving the pressure maximum.
This gives a quadratic pressure gap independent of the number of bonds.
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

open Filter
open scoped Topology

theorem shift_pos (β κ : ℝ) : 0 < shift β κ := by unfold shift; positivity

theorem response_continuous (hd : 0 < d) : Continuous (response d) :=
  Real.continuous_sinh.div (by unfold cell; fun_prop) (fun _ => (cell_pos hd _).ne')

theorem response_limit (hd : 0 < d) :
    Tendsto (fun x => response d x/x) (𝓝[>] 0) (𝓝 (1/(d+2))) := by
  have ht := (Real.hasDerivAt_sinh 0).tendsto_slope_zero_right
  simp only [zero_add,Real.sinh_zero,sub_zero,smul_eq_mul,Real.cosh_zero] at ht
  have hc : Continuous (cell d) := by unfold cell; fun_prop
  have hh := ht.div (hc.continuousWithinAt (s:=Set.Ioi 0) (x:=0)) (cell_pos hd _).ne'
  rw [show cell d 0 = d+2 by simp [cell]] at hh
  exact hh.congr (fun x => by simp only [Pi.div_apply,response]; ring)

theorem stationary (hd : 0 < d) (hu : d+2 < u) :
    ∃ m, 0 < m ∧ response d (u*m) = m := by
  have hp : 0 < u := by linarith
  have he := (response_limit hd).eventually_const_lt
    (show 1/u < 1/(d+2) from one_div_lt_one_div_of_lt (by positivity) hu)
  have hl : ∀ᶠ x in 𝓝[>] (0:ℝ), x < u/2 :=
    (eventually_lt_nhds (half_pos hp)).filter_mono nhdsWithin_le_nhds
  have hgt : ∀ᶠ x in 𝓝[>] (0:ℝ), 0 < x := self_mem_nhdsWithin
  obtain ⟨x,hx,hh,hx'⟩ := (hgt.and (he.and hl)).exists
  let f t := response d (u*t) - t
  have hcont : Continuous f := ((response_continuous hd).comp
    (continuous_const.mul continuous_id')).sub continuous_id'
  have ha : 0 < f (x/u) := by
    unfold f
    rw [mul_div_cancel₀ _ hp.ne',sub_pos,div_lt_iff₀ hp]
    rw [div_lt_div_iff₀ hp hx] at hh
    linarith only [hh]
  have hb := sub_neg.mpr (response_lt hd (u*(1/2)))
  have ht : x/u ≤ 1/2 := by rw [div_le_iff₀ hp]; linarith
  obtain ⟨m,hm,hm'⟩ := intermediate_value_Icc' ht hcont.continuousOn
    (show (0:ℝ) ∈ Set.Icc (f (1/2)) (f (x/u)) from ⟨hb.le,ha.le⟩)
  exact ⟨m,(div_pos hx hp).trans_le hm.1,sub_eq_zero.mp hm'⟩

def quartic (d u : ℝ) := gain d u * u^4/4
def profile (d u x : ℝ) := Real.log (cell d (u*x))/2 - u/2*x^2
def augmented (d u m x : ℝ) := profile d u x + quartic d u*(x^2-m^2)^2

theorem augmented_derivative (hd : 0 < d) (u m x : ℝ) :
    HasDerivAt (augmented d u m)
      (u*(response d (u*x)-x) + gain d u*u^4*x*(x^2-m^2)) x := by
  have hi := hasDerivAt_id' x
  have hc := (((Real.hasDerivAt_cosh (u*x)).comp x (hi.const_mul u)).const_mul 2).const_add d
  have ht := (hc.log (cell_pos hd (u*x)).ne').div_const 2
  convert! (ht.sub ((hi.pow 2).const_mul (u/2))).add
    ((((hi.pow 2).sub_const (m^2)).pow 2).const_mul (quartic d u)) using 1
  simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one,Function.comp_apply,Pi.pow_apply]
  unfold response quartic cell
  ring

theorem augmented_slope (hd : 0 < d) (hu : 0 < u) (hm : 0 < m)
    (hs : response d (u*m) = m) (hx : 0 < x) :
    deriv (augmented d u m) x = u^2*x*(slope d u (u*x)-slope d u (u*m)) := by
  rw [(augmented_derivative hd u m x).deriv,slope,slope,hs]
  field_simp
  ring

theorem profile_gap (hd : 0 < d) (hc : d < 4) (hu : 0 < u) (hm : 0 < m)
    (hs : response d (u*m) = m) (hx : x ∈ Set.Icc (0:ℝ) 1) :
    profile d u x ≤ profile d u m - quartic d u*(x^2-m^2)^2 := by
  have hcap : m ≤ 1 := by linarith [response_lt hd (u*m)]
  have hcont : Continuous (augmented d u m) :=
    continuous_iff_continuousAt.mpr fun y => (augmented_derivative hd u m y).continuousAt
  have hr {y : ℝ} (hy : 0 < y) (hz : y ≤ 1) : u*y ∈ Set.Ioc 0 u :=
    ⟨mul_pos hu hy,mul_le_of_le_one_right hu.le hz⟩
  have ht := slope_drop hd hc hu
  have hb : augmented d u m x ≤ augmented d u m m := by
    rcases le_total x m with h|h
    · have hmono : StrictMonoOn (augmented d u m) (Set.Icc 0 m) := by
        apply strictMonoOn_of_deriv_pos (convex_Icc _ _) hcont.continuousOn
        intro y hy
        rw [interior_Icc] at hy
        rw [augmented_slope hd hu hm hs hy.1]
        exact mul_pos (mul_pos (sq_pos_of_pos hu) hy.1) (sub_pos.mpr
          (ht (hr hy.1 (hy.2.le.trans hcap)) (hr hm hcap) (mul_lt_mul_of_pos_left hy.2 hu)))
      exact hmono.monotoneOn ⟨hx.1,h⟩ ⟨hm.le,le_rfl⟩ h
    have hanti : StrictAntiOn (augmented d u m) (Set.Icc m 1) := by
      apply strictAntiOn_of_deriv_neg (convex_Icc _ _) hcont.continuousOn
      intro y hy
      rw [interior_Icc] at hy
      have hy' := hm.trans hy.1
      rw [augmented_slope hd hu hm hs hy']
      exact mul_neg_of_pos_of_neg (mul_pos (sq_pos_of_pos hu) hy') (sub_neg.mpr
        (ht (hr hm hcap) (hr hy' hy.2.le) (mul_lt_mul_of_pos_left hy.1 hu)))
    exact hanti.antitoneOn ⟨le_rfl,hcap⟩ ⟨h,hx.2⟩ h
  simpa [augmented,le_sub_iff_add_le] using hb

theorem pressure_formula (n : ℕ) (κ β J x : ℝ) :
    pressure (bonds n κ) β J x = (2*n:ℕ)*profile (shift β κ) (β*J) x := by
  change logZ (energy n κ (J*x)) β - (β*J/2)*(2*n:ℕ)*x^2 = _
  rw [logZ_eq,profile,←mul_assoc β J x]
  push_cast
  ring

theorem gap (n : ℕ) (hc : shift β κ < 4) (hu : 0 < β*J)
    (hm : 0 < m) (hs : response (shift β κ) (β*J*m) = m) :
    Gap (bonds n κ) β J m 0 (quartic (shift β κ) (β*J)*m^2) := by
  have hd := shift_pos β κ
  have hg := gain_pos hd hc (β*J)
  have hq : 0 < quartic (shift β κ) (β*J) := by unfold quartic; positivity
  refine ⟨half_pos hu,hm,by linarith [response_lt hd (β*J*m)],by positivity,?_⟩
  intro x hx
  have hh := profile_gap hd hc hu hm hs hx
  have ht : m^2*(x-m)^2 ≤ (x^2-m^2)^2 := by
    rw [sq_sub_sq,mul_pow]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ hm.le (le_add_of_nonneg_left hx.1) 2) (sq_nonneg _)
  rw [pressure_formula,pressure_formula]
  have hn := Nat.cast_nonneg (α:=ℝ) (2*n)
  linear_combination ((2*n:ℕ):ℝ)*hh + (((2*n:ℕ):ℝ)*quartic (shift β κ) (β*J))*ht

end Dimer

end Squeezing.TiltedSpin
