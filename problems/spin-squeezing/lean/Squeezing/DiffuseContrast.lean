module

public import Squeezing.DiffuseDuhamel

@[expose] public section

/-!
# Contrast and field estimates with an averaged bond cost
-/

noncomputable section
namespace Squeezing.DiffuseSpin
open Filter ChainOperators Exchange Mixed
open scoped Topology InnerProductSpace

variable {N : ℕ} {p : ℝ}

open GraphEnergy SpinTraces HybridCasimir OAT TowerIdentity Velocity GuardHilbert Conjecture
open Ward hiding ad
variable {H A : Op N} {k : ℕ} {J R t : ℝ}
open MixedNoise GraphEnergy.Thermal
variable {B : Op N}
open Parity HybridProduct GraphCost
variable {K : Op N} {T : Mat N} {L : ℝ}

def radius (T : Mat N) := Real.sqrt (frob T)

theorem radius_pos (T : Mat N) : 0 ≤ radius T := Real.sqrt_nonneg _

theorem row_len (T : Mat N) : len (fun i => len (T i)) = radius T := by
  apply (sq_eq_sq₀ (len_pos _) (radius_pos _)).mp
  rw [radius,Real.sq_sqrt (frob_nonneg _)]
  simp only [len_sq,frob]

theorem bound_mono (k : ℕ) (hj : 0 ≤ J) {s t : ℝ} (h : |s| ≤ |t|) :
    bound k J s ≤ bound k J t := by
  unfold bound
  have hp := speed_pos k hj
  gcongr

theorem at_most {s t : ℝ} (h : s ∈ Set.uIcc 0 t) : |s| ≤ |t| := by
  simpa only [sub_zero] using interval_gap h Set.left_mem_uIcc

theorem rest_at_most {s t : ℝ} (h : s ∈ Set.uIcc 0 t) : |t-s| ≤ |t| := by
  simpa only [sub_zero] using interval_gap Set.right_mem_uIcc h

def growth (k : ℕ) (J L t : ℝ) := bound (max k 2) (J+L) t

theorem growth_pos (k : ℕ) (J L t : ℝ) : 0 < growth k J L t := bound_pos _ _ _

theorem growth_mono (k : ℕ) (hj : 0 ≤ J) (hl : 0 ≤ L) {s t : ℝ} (h : |s| ≤ |t|) :
    growth k J L s ≤ growth k J L t := bound_mono _ (add_nonneg hj hl) h

theorem z_total (hk : Rotational K) (hb : Bonds T L) (a : Expansion K k J R)
    (hp : 0 ≤ p) (hu : p ≤ 1) (t : ℝ) :
    len (fun j => amplitude (system K T) p t (row Z (T j))) ≤ growth k J L t * radius T := by
  have hh := growth_pos k J L t
  refine (len_upper (fun _ => amp_pos _ _ _ _) (fun j => z_noise (system_symmetric hk _)
    (system_expansion a hb) (system_reflection hk _) hp hu t (T j))).trans_eq ?_
  rw [len_scale,row_len,←growth,abs_of_pos hh]

theorem contrast (hk : Rotational K) (hb : Bonds T L) (a : Expansion K k J R)
    (hp : 0 ≤ p) (hu : p ≤ 1) (t : ℝ) :
    len (change (system K T) p t) ≤ |t| * growth k J L t ^2 * radius T := by
  have hf := a.grow (le_max_left k 2) (le_add_of_nonneg_right hb.positive) le_rfl
  rw [mul_assoc, sq, mul_assoc (growth k J L t)]
  apply drift_total hk
  intro s hs
  refine (drift_bound hk hb.symm hf hp hu t s).trans ?_
  exact mul_le_mul (growth_mono _ a.positive hb.positive (rest_at_most hs))
    ((z_total hk hb a hp hu s).trans (mul_le_mul_of_nonneg_right
      (growth_mono _ a.positive hb.positive (at_most hs)) (radius_pos _)))
    (len_pos _) (growth_pos _ _ _ _).le

theorem shift_total (h : H.toLinearMap.IsSymmetric) (hb : Bonds T L)
    (hp : 0 ≤ p) (hu : p ≤ 1) (t : ℝ) :
    len (fun i => signal H p t (field X (p/2) (T i))) ≤ L * len (change H p t) := by
  rw [←len_abs (change H p t)]
  apply hb.weight.control
  intro i
  rw [signal_field h hp hu]
  refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
  simp only [abs_mul,weights,change]

theorem x_total (hk : Rotational K) (hb : Bonds T L) (a : Expansion K k J R)
    (hp : 0 ≤ p) (hu : p ≤ 1) (t : ℝ) :
    len (fun j => amplitude (system K T) p t (field X (p/2) (T j))) ≤
      (growth k J L t + L * |t| * growth k J L t ^2) * radius T := by
  have hh := growth_pos k J L t
  have he := system_symmetric hk T
  refine (len_upper (fun _ => amp_pos _ _ _ _) (fun j => noise he (system_expansion a hb)
    hp hu true (p/2) t (T j))).trans ?_
  refine (len_add (fun i => growth k J L t * len (T i))
    (fun i => |signal (system K T) p t (field X (p/2) (T i))|)).trans ?_
  rw [len_scale,abs_of_pos hh,row_len,len_abs]
  refine (add_le_add le_rfl ((shift_total he hb hp hu _).trans
    (mul_le_mul_of_nonneg_left (contrast hk hb a hp hu t) hb.positive))).trans_eq ?_
  ring

end Squeezing.DiffuseSpin
