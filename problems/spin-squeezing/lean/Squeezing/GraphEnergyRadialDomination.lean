module

public import Squeezing.GraphEnergyRadialObservable

@[expose] public section

/-!
# A one-sided trace comparison for every joint spin and charge statistic
-/

noncomputable section
namespace Squeezing.GraphEnergy.Radial
open ChainOperators SpinTraces OAT HybridCasimir GuardHilbert
open Conjecture Exchange CollectiveTraces QuarticThermal QuarticThermal.Distance
open scoped InnerProductSpace

variable {N : ℕ} {ι : Type} [Fintype ι]

open MeanField Sharp
open WeightedTorque (bound_single bounds_pair prefactor logZ_bounds mismatch_thermal)
open HybridGibbs Mixed MixedNoise Velocity.Pointer ProductEnergy GraphDynamics
open Layer.Thermal (pressure Ordered)
variable {P : Mat N} {A : Single} {u v c m J Jz β t : ℝ}

open RotationSpectrum (Magnet)
open Gaussian (system tailCost)

open Gaussian (charge step level)
open GraphSpin (P_hermitian P_idem P_commute P_sum P_level P_casimir)

open HybridQuench GibbsSymmetry
variable {D : Op N} {i j k l : Fin N}

theorem projected_axial (f : (system J Jz P).Frame) (hn : 0 < N) (l : ℕ) (i : f.ι) :
    charge f i ^ 2 * ‖GraphSpin.P N l (f.B i)‖^2 ≤
      GraphSpin.value N l / N * ‖GraphSpin.P N l (f.B i)‖^2 := by
  let w := GraphSpin.P N l (f.B i)
  have hz : Commute (GraphSpin.P N l) (component Z (uniform N)) := by
    rw [component_uniform,←z_halfSpin]
    exact commute_scale ((P_commute _ (Rotational.total_spin N).z).pow_right 2) _
  have ha : component Z (uniform N) w = ((charge f i^2:ℝ):ℂ) • w := by
    unfold w
    rw [←mul_apply_eq_comp,←hz.eq,mul_apply_eq_comp,charge_square f,map_smul]
  have hb : V (uniform N) (uniform N) (uniform N) w =
      ((GraphSpin.value N l / N:ℝ):ℂ) • w := by
    unfold w
    rw [V_uniform,smul_apply,P_level,smul_smul,div_eq_inv_mul,Complex.ofReal_mul]
  have hh : expval (component Z (uniform N)) w ≤
      expval (V (uniform N) (uniform N) (uniform N)) w := by
    rw [V,form_add,form_add]
    exact le_add_of_nonneg_left (add_nonneg (component_nonneg x_axis (uniform_psd hn) _)
      (component_nonneg y_axis (uniform_psd hn) _))
  rw [expval,expval,ha,hb,inner_smul_right,inner_smul_right,Complex.re_ofReal_mul,
    Complex.re_ofReal_mul,Ward.norm_square] at hh
  exact hh

theorem score_nonneg (f : (system J Jz P).Frame) (hn : 0 < N) (hJ : 0 ≤ J) (hz : 0 ≤ Jz)
    (l : ℕ) (i : f.ι) (hp : ‖GraphSpin.P N l (f.B i)‖ ≠ 0) :
    0 ≤ uniformScore N l J Jz (charge f i) := by
  have hh := le_of_mul_le_mul_right (projected_axial f hn l i) (sq_pos_of_ne_zero hp)
  rw [uniformScore]
  simp only [div_eq_mul_inv] at hh ⊢
  linarith only [mul_le_mul_of_nonneg_left hh hJ,mul_nonneg hz (sq_nonneg (charge f i))]

theorem exp_support (x y : ℝ) : Real.exp x ≤ Real.exp y + Real.exp x * (x-y) := by
  have hh := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (y-x)) (Real.exp_pos x).le
  rw [←Real.exp_add,add_sub_cancel] at hh
  linarith only [hh]

def lowerScore (N l : ℕ) (J Jz β : ℝ) (q : ℝ) :=
  β/2 * (uniformScore N l J Jz q - (2*J+Jz)/2)

/-- On a spin sector, arbitrary nonnegative charge weights admit the uniform
Gibbs score as a lower bound, up to an explicit volume-independent cost. -/
theorem domination (f : (system J Jz P).Frame) (h : Regular P 0) (hn : 0 < N)
    (hJ : 0 ≤ J) (hz : 0 ≤ Jz) (hβ : 0 ≤ β) (l : Fin (N+1)) {a : ℝ → ℝ}
    (ha : ∀ q, 0 ≤ a q) :
    ∑ i, a (charge f i) * ‖GraphSpin.P N l.val (f.B i)‖^2 *
      Real.exp (lowerScore N l.val J Jz β (charge f i)) ≤
      f.partition β * ∑ i, weight f β i l * a (charge f i) := by
  let b := fun q => a q * Real.exp (lowerScore N l.val J Jz β q)
  let p := fun i => ‖GraphSpin.P N l.val (f.B i)‖^2
  have hh := test_comparison f h hn hJ hz l.val
    (show ∀ q, 0 ≤ b q from fun q => mul_nonneg (ha q) (Real.exp_pos _).le)
  have hx := mul_le_mul_of_nonneg_left hh (div_nonneg hβ (by norm_num : (0:ℝ) ≤ 2))
  apply le_of_add_le_add_right (a:=β/2*∑ i, b (charge f i)*p i*(-2*f.E i))
  refine le_trans ?_ (add_le_add_right hx _)
  simp only [p,Finset.mul_sum,←Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have he := mul_le_mul_of_nonneg_left
    (exp_support (lowerScore N l.val J Jz β (charge f i)) (-β*f.E i))
    (mul_nonneg (ha (charge f i)) (sq_nonneg ‖GraphSpin.P N l.val (f.B i)‖))
  rw [weight,Magnet.Frame.prob,←mul_assoc (f.partition β),←mul_assoc (f.partition β),
    mul_div_cancel₀ _ (f.partition_pos β).ne']
  dsimp [b]
  unfold lowerScore at he ⊢
  linarith only [he]

theorem tracial_lower (f : (system J Jz P).Frame) (h : Regular P 0) (hn : 0 < N)
    (hJ : 0 ≤ J) (hz : 0 ≤ Jz) (hβ : 0 ≤ β) (l : Fin (N+1)) {a : ℝ → ℝ}
    (ha : ∀ q, 0 ≤ a q) :
    Real.exp (-(β*(2*J+Jz)/4)) *
      (∑ i, a (charge f i) * ‖GraphSpin.P N l.val (f.B i)‖^2) ≤
      f.partition β * ∑ i, weight f β i l * a (charge f i) := by
  refine le_trans ?_ (domination f h hn hJ hz hβ l ha)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases hp : ‖GraphSpin.P N l.val (f.B i)‖ = 0
  · simp [hp]
  rw [mul_comm]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (mul_nonneg (ha _) (sq_nonneg _))
  rw [lowerScore]
  linarith only [mul_nonneg hβ (score_nonneg f hn hJ hz l.val i hp)]


end Squeezing.GraphEnergy.Radial
