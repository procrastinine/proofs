module

public import Squeezing.ChargeLimitDiagonal

@[expose] public section

/-!
# Locality in the charge basis
-/

noncomputable section
namespace Squeezing.ChargeLimit
open ChainOperators Conjecture GuardHilbert HybridGibbs Mixed MixedNoise
open GraphEnergy GraphEnergy.Thermal GraphEnergy.MeanField ProductEnergy
open Velocity hiding prepared
open Velocity.Pointer TowerIdentity
open Ward hiding ad
open scoped InnerProductSpace
open GibbsSymmetry Exchange FieldRotation HybridProduct SignedReadout ThermalTail SpinBath OAT
open Filter
open scoped Topology
variable {N : ℕ} {σ L R A B G T U F H : Op N} {p x h s t b z C u v q : ℝ}

open Axial (profile profile_apply profile_symmetric)
variable {f g : ℝ → ℝ}

def ramp (N : ℕ) (u m : ℝ) := min 1 (max 0 (2*m/Real.sqrt N - u))

def screen (N : ℕ) (u : ℝ) := profile N (ramp N u)

def mass (N : ℕ) (u : ℝ) := avg N (fun m => ramp N u m ^ 2)

theorem ramp_unit (N : ℕ) (u m : ℝ) : ramp N u m ∈ Set.Icc (0:ℝ) 1 :=
  ⟨le_min zero_le_one (le_max_left _ _),min_le_left _ _⟩

theorem symmetric (N : ℕ) (u : ℝ) : (screen N u).toLinearMap.IsSymmetric :=
  profile_symmetric _ _

theorem screen_norm (N : ℕ) (u : ℝ) : ‖screen N u‖ ≤ 1 := by
  apply ChainOperators.diagonal_norm _ _ zero_le_one
  intro x
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (ramp_unit _ _ _).1]
  exact (ramp_unit _ _ _).2

theorem mass_nonneg (N : ℕ) (u : ℝ) : 0 ≤ mass N u :=
  (avg_const N 0).symm.le.trans (avg_le N (fun _ => sq_nonneg _))

theorem q_test (hu : U ∈ unitary (Op N)) (hz : Commute U (jz N)) (hn : 0 < (N:ℝ))
    (p u : ℝ) :
    u*Real.sqrt N/2 * mass N u ≤
      mean (evolve U (state N p 0)) (screen N u * jz N * screen N u) := by
  rw [screen,charge_filter,moved_profile hu hz,mass,←avg_mul]
  apply avg_le
  intro m
  by_cases he : 2*m/Real.sqrt N ≤ u
  · simp only [ramp,max_eq_left (sub_nonpos.mpr he),min_eq_right zero_le_one,
      zero_pow (by decide : 2 ≠ 0),mul_zero,le_refl]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  linarith only [(lt_div_iff₀ (Real.sqrt_pos.mpr hn)).mp (lt_of_not_ge he)]

theorem ramp_step (i : Fin N) (x : Config N) (u : ℝ) :
    |ramp N u (bathCharge x/2)-ramp N u (bathCharge (ChainOperators.flip i x)/2)| ≤
      2/Real.sqrt N := by
  rw [ChargeWave.spin_flip]
  have hs : 0 ≤ 2/Real.sqrt N := by positivity
  unfold ramp
  refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le (by simpa using hs) ?_)
  refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le (by simpa using hs) ?_)
  cases h : x i
  all_goals
    simp only [Bool.false_eq_true,ite_false,ite_true]
    rw [show 2*(bathCharge x/2 - _)/Real.sqrt N =
          2*(bathCharge x/2)/Real.sqrt N - _ from by rw [mul_sub,sub_div]]
    simp only [mul_one,mul_neg,neg_div]
    rw [abs_le]
    constructor <;> linarith

theorem site_comm (i : Fin N) (u : ℝ) :
    ‖transverseSite i 1 0 * screen N u - screen N u * transverseSite i 1 0‖ ≤
      1/Real.sqrt N := by
  let g (x : Config N) :=
    ((ramp N u (bathCharge (ChainOperators.flip i x)/2) - ramp N u (bathCharge x/2):ℝ):ℂ)
  have hg : ‖diagonal g‖ ≤ 2/Real.sqrt N := by
    apply ChainOperators.diagonal_norm _ _ (by positivity)
    intro x
    unfold g
    rw [Complex.norm_real,Real.norm_eq_abs,abs_sub_comm]
    exact ramp_step _ _ _
  have he : transverseSite i 1 0 * screen N u - screen N u * transverseSite i 1 0 =
      diagonal g * transverseSite i 1 0 := by
    apply ContinuousLinearMap.ext
    intro v
    apply PiLp.ext
    intro x
    let y := ChainOperators.flip i x
    let a (z : Config N) := (ramp N u (bathCharge z/2):ℂ)
    let c := (-(↑(1:ℝ):ℂ)*Complex.I)
    change Exchange.z x i * (((0:ℝ):ℂ) * (a x * v x) + c * (a y * v y)) -
        a x * (Exchange.z x i * (((0:ℝ):ℂ) * v x + c * v y)) =
        g x * (Exchange.z x i * (((0:ℝ):ℂ) * v x + c * v y))
    rw [show g x = a y - a x from Complex.ofReal_sub _ _,Complex.ofReal_zero]
    ring
  rw [he]
  refine (norm_mul_le _ _).trans ?_
  exact (mul_le_mul hg (transverseSite_norm i 1 0 (by norm_num)) (by positivity)
      (by positivity)).trans_eq (by ring)

theorem screen_comm (N : ℕ) (u : ℝ) :
    ‖jy N * screen N u - screen N u * jy N‖ ≤ Real.sqrt N := by
  rw [jy,transverse,Finset.sum_mul,Finset.mul_sum,←Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => site_comm i u).trans_eq ?_)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,←mul_div_assoc,mul_one,
    ←Real.sq_sqrt (Nat.cast_nonneg N)]
  rw [Real.sqrt_sq (by positivity)]
  by_cases hs : Real.sqrt N = 0
  · rw [hs]; norm_num
  field_simp

end Squeezing.ChargeLimit
