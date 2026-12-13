module

public import Squeezing.WeakAxisReadout
public import Squeezing.RadiusLaw

@[expose] public section

/-!
# A uniform detector estimate for finite periodic spin-half chains
-/

noncomputable section
namespace Squeezing.WeakAxis
open Finset ChainOperators SpinTraces OAT HybridCasimir GuardHilbert Exchange
  CollectiveTraces Conjecture GraphEnergy Mixed QuarticThermal
open scoped ComplexConjugate InnerProductSpace
open Complex (I)
variable {N : ℕ} [NeZero N] {g c h t a : ℝ} {v w : Space N}

open Clipped.Path (cycleBonds cycleEnergy)
variable {r : ℕ} {y z : ℝ}

open DiffuseSpin MixedNoise Velocity
variable {b : ℕ} {φ : Space N}

/-- The error is measured in units of the initial transverse spin noise. -/
def accuracy (N b : ℕ) (g a t : ℝ) :=
    124 * (a/Real.sqrt N + 1/Real.sqrt b) * (1+g*|t|)^3 +
    44 * Real.sqrt (g*N*b) * (1+g*|t|)

omit [NeZero N] in
theorem accuracy_mono {s : ℝ} (hg : 0 ≤ g) (ha : 0 ≤ a) (hs : |s| ≤ |t|) :
    accuracy N b g a s ≤ accuracy N b g a t := by
  unfold accuracy
  gcongr

omit [NeZero N] in
theorem count_start (N : ℕ) : expval (count N) (plusX N) = 1 := by
  rw [expval,count_plus]
  exact (norm_sq_eq_re_inner (𝕜:=ℂ) (plusX N)).symm.trans (by rw [plusX_norm,one_pow])

namespace Interval
variable (p : Interval N r g a)
include p

theorem contrast (t : ℝ) :
    |magnetization (output (generator N g) 1 t)-1| ≤
      16*a/N * (1+g*|t|)^2 := by
  have hN := p.proper
  have hn : 0 < (N:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt hN
  have he : 1 < N := lt_of_le_of_lt p.length p.proper
  have hg := p.positive
  let v := flow N g t (plusX N)
  have hv : ‖v‖ = 1 := (flow_norm _).trans (plusX_norm _)
  have hh : magnetization (output (generator N g) 1 t)-1 =
      -(2/(N:ℝ)*expval (Radius.number N) v) := by
    rw [pure_output,magnetization,GraphCost.quench,mean,projector_trace,
      Radius.number_eq,eval_sub,expval_rsmul,eval_one,hv]
    change 2/(N:ℝ)*expval (jx N) v - 1 = _
    field_simp
    ring
  have hd : expval (Radius.number N) v ≤ 8*a*(1+g*|t|)^2 := by
    have hi := p.mean_flow (plusX N) t
    rw [count_start,budget_eval,energy_plus he,plusX_norm] at hi
    apply le_trans (show expval (Radius.number N) v ≤ expval (count N) v by
      rw [count_eval]; exact le_add_of_nonneg_left (sq_nonneg _))
    refine hi.trans ?_
    conv_rhs => rw [sq,←mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    linarith only [p.large]
  rw [hh,abs_neg,abs_of_nonneg (mul_nonneg (by positivity) (Radius.number_nn _))]
  apply (mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ 2/(N:ℝ))).trans_eq
  ring

end Interval

namespace Window
variable (p : Window N r b g a h)
include p

theorem signal (t : ℝ) :
    |magnetization (output (generator N g) 1 t)-1| ≤ accuracy N b g a t := by
  have hg := p.positive
  have ha := zero_lt_one.trans_le p.toInterval.large
  have hn : 1 ≤ (N:ℝ) := by exact_mod_cast p.two.le
  have hn' := zero_lt_one.trans_le hn
  refine (p.toInterval.contrast t).trans ?_
  unfold accuracy
  apply le_add_of_le_of_nonneg _ (by positivity)
  have hm : Real.sqrt N ≤ N := by
    rw [Real.sqrt_le_iff]
    exact ⟨hn'.le,by nlinarith only [hn]⟩
  refine mul_le_mul ?_ (pow_le_pow_right₀ (le_add_of_nonneg_right
    (mul_nonneg hg.le (abs_nonneg _))) (by decide)) (by positivity) (by positivity)
  have hd := div_le_div_of_nonneg_left ha.le (Real.sqrt_pos_of_pos hn') hm
  rw [mul_div_assoc]
  linarith only [hd,show 0 ≤ a/Real.sqrt N by positivity,show 0 ≤ 1/Real.sqrt b by positivity]

theorem noise (t : ℝ) :
    2 * Ward.prepared (state N 1 0) (slip (generator N g) 1 (2*g) t) /
      Real.sqrt N ≤ accuracy N b g a t := by
  obtain ⟨φ,hφ⟩ := p.exists_cut
  have hn : 0 < (N:ℝ) := by exact_mod_cast (zero_lt_one.trans p.two)
  have hb : 0 < (b:ℝ) := by exact_mod_cast p.start
  rw [Radius.prepared_pure]
  apply (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hφ.total_slip t) (by norm_num : (0:ℝ) ≤ 2))
    (Real.sqrt_nonneg _)).trans_eq
  unfold accuracy
  field_simp
  ring

theorem finite (t : ℝ) :
    Estimate (output (generator N g) 1 t) 1 (g*t) (accuracy N b g a t) := by
  have hc := generator_charge N g
  have hs := symmetric N g
  refine ⟨output_centered p.two hs hc (generator_reflection _ _) zero_le_one le_rfl t,
    p.signal t,fun u v => ?_⟩
  have hu := detector_change hs hc zero_le_one le_rfl (2*g) t u v
  rw [detector_initial p.two zero_le_one le_rfl,shear_value] at hu
  exact hu.trans (mul_le_mul_of_nonneg_right (p.noise t) (abs_nonneg _))

end Window
end Squeezing.WeakAxis
