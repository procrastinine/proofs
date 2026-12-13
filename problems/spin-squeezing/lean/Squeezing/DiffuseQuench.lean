module

public import Squeezing.DiffuseEnvelope
public import Squeezing.ProductEnergyAction

@[expose] public section

/-!
# The microscopic product quench on the growing time window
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

def output (H : Op N) (p t : ℝ) := evolve (propagator H t) (state N p 0)

def shear (p d t : ℝ) := t*(p*d/2)
def slip (H : Op N) (p d t : ℝ) :=
  translate H (jy N) t - (shear p d t:ℂ) • jz N - jy N

theorem slip_deriv (h : H.toLinearMap.IsSymmetric) (hc : Commute H (jz N)) (p d t : ℝ) :
    HasDerivAt (fun s => translate H (jy N) s - (shear p d s:ℂ) • jz N)
      (translate H (slopeError H p d) t) t := by
  let A := ((p*d/2:ℝ):ℂ) • jz N
  have he (s : ℝ) : (shear p d s:ℂ) • jz N = s • A := by
    rw [shear,Complex.ofReal_mul]
    unfold A
    rw [←smul_assoc,Complex.real_smul]
  have hd := (derivative_at h (jy N) t).sub ((hasDerivAt_id' t).smul_const A)
  rw [one_smul] at hd
  simp only [he,slopeError,translate_sub,translate_smul,translate_unchanged h hc]
  exact hd

theorem spin_error (hk : Rotational K) (hb : Bonds T L) (a : Expansion K k J R)
    (hp : 0 ≤ p) (hu : p ≤ 1) (d t : ℝ) :
    prepared (state N p 0) (slip (system K T) p d t) ≤ major k J L t * deviation T d := by
  let H := system K T
  let C := (4+L) * growth k J L t ^3 * Real.exp |t|
  have hd (s : ℝ) (hs : s ∈ Set.uIcc 0 t) :
      ProductEnergy.rms (state N p 0) (translate H (slopeError H p d) s) ≤ C * deviation T d :=
    (slope_bound hk hb a hp hu _ _).trans (mul_le_mul_of_nonneg_right
      (envelope k a.positive hb.positive (at_most hs)) (deviation_pos _ _))
  have he := ProductEnergy.rms_path (product_density N hp hu).positive
    (slip_deriv (system_symmetric hk T) (system_charge hk T) p d) hd
  have hz : (shear p d 0:ℂ) • jz N = 0 := by
    rw [shear,zero_mul,Complex.ofReal_zero,zero_smul ℂ (jz N)]
  rw [translate_zero,hz,sub_zero,sub_zero,mul_right_comm] at he
  exact he.trans (mul_le_mul_of_nonneg_right (integrate_envelope _ _ _ hb.positive)
    (deviation_pos _ _))

theorem sum_root (w : Fin N → ℝ) : |∑ i, w i| ≤ Real.sqrt N * len w := by
  rw [←sq_le_sq₀ (abs_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (len_pos _)),sq_abs,
    mul_pow,Real.sq_sqrt (by positivity),len_sq]
  simpa using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin N => (1:ℝ)) w

theorem total_change (H : Op N) (p t : ℝ) :
    |mean (output H p t) (jx N) - N*p/2| ≤ Real.sqrt N * len (change H p t) := by
  have he : ∑ i, change H p t i = mean (output H p t) (jx N) - N*p/2 := by
    simp only [change,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      nsmul_eq_mul,output,Pointer.after_mean,signal,x_sum,Pointer.mean_sum]
    ring
  rw [←he]
  exact sum_root _

def error (k : ℕ) (J L : ℝ) (T : Mat N) (d t : ℝ) :=
  (2 * (major k J L t * deviation T d)) / Real.sqrt N

theorem error_pos (k : ℕ) (J : ℝ) (hl : 0 ≤ L) (T : Mat N) (d t : ℝ) :
    0 ≤ error k J L T d t := by
  have hh := major_pos k J t hl
  have hd := deviation_pos T d
  unfold error
  positivity

theorem error_mono (k : ℕ) (hj : 0 ≤ J) (hl : 0 ≤ L) (T : Mat N) (d : ℝ) {s t : ℝ}
    (hs : |s| ≤ |t|) : error k J L T d s ≤ error k J L T d t := by
  have hd := deviation_pos T d
  unfold error
  gcongr
  exact major_mono k hj hl hs

theorem polarization (hn : 0 < N) (hk : Rotational K) (hb : Bonds T L)
    (a : Expansion K k J R) (hp : 0 ≤ p) (hu : p ≤ 1) (d t : ℝ) :
    |magnetization (output (system K T) p t) - p| ≤ error k J L T d t := by
  have hc := (contrast hk hb a hp hu t).trans
    (mul_le_mul (major_contrast k a.positive hb.positive t)
      (le_add_of_nonneg_right (len_pos (defect T d))) (radius_pos _)
      (major_pos _ _ _ hb.positive).le)
  have hh := (total_change (system K T) p t).trans (mul_le_mul_of_nonneg_left hc
    (Real.sqrt_nonneg _))
  have hn' : 0 < (N:ℝ) := by positivity
  rw [magnetization]
  conv_lhs => arg 1; rhs; rw [←show 2/(N:ℝ)*(N*p/2) = p by field_simp]
  rw [←mul_sub,abs_mul,
    abs_of_pos (by positivity : 0 < 2/(N:ℝ))]
  refine (mul_le_mul_of_nonneg_left hh (by positivity)).trans_eq ?_
  rw [error,deviation]
  field_simp
  rw [Real.sq_sqrt hn'.le]

end Squeezing.DiffuseSpin
