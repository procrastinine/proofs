module

public import Squeezing.ChargeLimitDiagonal

@[expose] public section

/-!
# Bounded rotations with a linear sine on the central interval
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

open ChargeWave (phase norm_phase phase_add)
variable {f g : ℝ → ℝ} {a c y r w d m k : ℝ}

def cut (r x : ℝ) := min r (max (-r) x)

theorem cut_odd (hr : 0 ≤ r) (x : ℝ) : cut r (-x) = -cut r x := by
  unfold cut
  simp only [min_def,max_def]
  split_ifs <;> linarith

theorem cut_abs (hr : 0 ≤ r) (x : ℝ) : |cut r x| ≤ r :=
  abs_le.mpr ⟨le_min (by linarith) (le_max_left ..),min_le_left ..⟩

theorem cut_lip (r x y : ℝ) : |cut r x - cut r y| ≤ |x-y| := by
  refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le ?_ ?_)
  · simp
  exact (abs_max_sub_max_le_max _ _ _ _).trans (by simp)

theorem cut_small (hr : 0 ≤ r) (x : ℝ) : |cut r x| ≤ |x| := by
  simpa [cut,max_eq_right (neg_nonpos.mpr hr),min_eq_right hr] using cut_lip r x 0

theorem cut_cost (hr : 0 ≤ r) (x : ℝ) : |cut r x - x| = max (|x|-r) 0 := by
  unfold cut
  simp only [min_def,max_def,abs_eq_max_neg]
  split_ifs <;> linarith

def bend (r x : ℝ) := Real.arcsin (cut r x)

theorem bend_odd (hr : 0 ≤ r) (x : ℝ) : bend r (-x) = -bend r x := by
  rw [bend,cut_odd hr,Real.arcsin_neg,bend]

theorem bend_sin (hr : 0 ≤ r) (hr' : r ≤ 1) (x : ℝ) : Real.sin (bend r x) = cut r x := by
  obtain ⟨ha,hb⟩ := abs_le.mp ((cut_abs hr x).trans hr')
  exact Real.sin_arcsin ha hb

theorem bend_cos (r x : ℝ) : Real.cos (bend r x) = √(1-(cut r x)^2) := Real.cos_arcsin _

theorem bend_signal (hr : 0 ≤ r) (hr' : r ≤ 1) (x : ℝ) :
    1-x^2 ≤ Real.cos (bend r x) := by
  have h1 : (cut r x)^2 ≤ x^2 := sq_le_sq.mpr (cut_small hr x)
  have h2 : (cut r x)^2 ≤ 1 := by
    simpa using pow_le_pow_left₀ (abs_nonneg _) ((cut_abs hr x).trans hr') 2
  rw [bend_cos]
  have hs := Real.sq_sqrt (sub_nonneg.mpr h2)
  have h0 := Real.sqrt_nonneg (1 - cut r x ^ 2)
  nlinarith only [hs,h0,h1,sq_nonneg (cut r x)]


theorem bend_floor (hr : 0 ≤ r) (hr' : r ≤ 1) (x : ℝ) :
    1-r^2 ≤ Real.cos (bend r x) := by
  rw [bend_cos]
  apply le_trans _ (Real.sqrt_le_sqrt (sub_le_sub_left
    (show (cut r x)^2 ≤ r^2 from sq_le_sq.mpr (by rw [abs_of_nonneg hr]; exact cut_abs hr x)) 1))
  have h2 : 0 ≤ 1-r^2 := by nlinarith
  nlinarith [Real.sq_sqrt h2,Real.sqrt_nonneg (1-r^2)]

theorem bend_cos_lip (hr : 0 ≤ r) (hr' : r < 1) (x y : ℝ) :
    |Real.cos (bend r x)-Real.cos (bend r y)| ≤ |x-y|/(1-r^2) := by
  let a := Real.cos (bend r x)
  let b := Real.cos (bend r y)
  have ha : 1-r^2 ≤ a := bend_floor hr hr'.le _
  have hb : 1-r^2 ≤ b := bend_floor hr hr'.le _
  have hs : 0 < 1-r^2 := by nlinarith
  have he : (a-b)*(a+b) = -(cut r x-cut r y)*(cut r x+cut r y) := by
    have f (x : ℝ) := Real.sin_sq_add_cos_sq (bend r x)
    simp only [bend_sin hr hr'.le] at f
    dsimp [a,b]
    linear_combination f x - f y
  have hz : |cut r x+cut r y| ≤ 2 :=
    (abs_add_le ..).trans (by linarith [cut_abs hr x,cut_abs hr y])
  apply (le_div_iff₀ hs).mpr
  change |a-b| * (1-r^2) ≤ _
  have h := mul_le_mul (cut_lip r x y) hz (abs_nonneg _) (abs_nonneg _)
  rw [←abs_neg (cut r x - cut r y),←abs_mul,←he,abs_mul,abs_of_pos (by linarith : 0<a+b)] at h
  linarith only [h,mul_le_mul_of_nonneg_left
    (show 2*(1-r^2) ≤ a+b by linarith only [ha,hb]) (abs_nonneg (a-b))]

theorem unit_phase (x : ℝ) :
    ChargeWave.phase x = (Real.cos x:ℂ) + (Real.sin x:ℂ)*Complex.I := by
  rw [ChargeWave.phase,mul_comm,Complex.exp_mul_I,Complex.ofReal_cos,Complex.ofReal_sin]

def slope (r : ℝ) := 1 + 1/(1-r^2)

theorem slope_pos (hr : 0 ≤ r) (hr' : r < 1) : 0 < slope r :=
  add_pos one_pos (one_div_pos.mpr (by nlinarith))

theorem bend_lip (hr : 0 ≤ r) (hr' : r < 1) (x y : ℝ) :
    ‖ChargeWave.phase (bend r x) - ChargeWave.phase (bend r y)‖ ≤ slope r * |x-y| := by
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  simp [unit_phase,bend_sin hr hr'.le,-Complex.ofReal_cos]
  unfold slope
  exact (add_le_add (bend_cos_lip hr hr' x y) (cut_lip r x y)).trans_eq (by ring)

end Squeezing.ChargeLimit
