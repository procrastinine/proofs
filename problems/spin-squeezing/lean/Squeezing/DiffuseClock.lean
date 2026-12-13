module

public import Squeezing.DiffuseXXZ

@[expose] public section

/-!
# An explicit logarithmic time from the mean squared coupling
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
variable {n : ℕ → ℕ} {ρ : ∀ i, Op (n i)} {r s e : ℕ → ℝ}
open GraphDynamics GraphEnergy.MeanField
variable {P : ∀ i, Mat (n i)} {c Jz β : ℝ}

def width (P : Mat N) := Real.sqrt (Real.sqrt (frob P / N))

def duration (P : Mat N) (k : ℕ) (J L : ℝ) :=
  Real.log (width P)⁻¹ / exponent k J L

def sampleTime (P : Mat N) (J Jz : ℝ) := duration P 2 (2*|J|) |J-Jz|

theorem frob_one {T : Mat N} (hr : Regular T 0) (hn : 0 < N) : 1 ≤ frob T := by
  have hp : (0:ℝ) < N := by positivity
  have he (i : Fin N) : (1:ℝ) ≤ N * ∑ j, (T i j)^2 := by
    have hh := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin N => (1:ℝ)) (T i)
    simpa [hr.rows] using hh
  have h := Finset.sum_le_sum (s:=Finset.univ) fun i _ => he i
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,←Finset.mul_sum] at h
  exact le_of_mul_le_mul_left h hp

theorem width_pos {T : Mat N} (hr : Regular T 0) (hn : 0 < N) :
    0 < width T := by
  have hf := zero_lt_one.trans_le (frob_one hr hn)
  unfold width
  positivity

theorem width_sq (T : Mat N) : width T ^ 2 = Real.sqrt (frob T) / Real.sqrt N := by
  rw [width,Real.sq_sqrt (Real.sqrt_nonneg _),Real.sqrt_div (frob_nonneg _)]

theorem duration_bound {T : Mat N} (hr : Regular T 0) (hn : 0 < N)
    (k : ℕ) (hj : 0 ≤ J) {L : ℝ} (hl : 0 ≤ L) :
    duration T k J L ≤ Real.log N := by
  have hN : (1:ℝ) ≤ N := by exact_mod_cast hn
  have hp : (0:ℝ) < N := by positivity
  have hf := frob_one hr hn
  have hw := width_pos hr hn
  have hv : (width T)⁻¹ ≤ (N:ℝ) := by
    rw [inv_le_comm₀ hw hp,←sq_le_sq₀ (by positivity) hw.le,width,Real.sq_sqrt
      (Real.sqrt_nonneg _),←sq_le_sq₀ (by positivity) (Real.sqrt_nonneg _),
      Real.sq_sqrt (div_nonneg (frob_nonneg _) hp.le),inv_pow,inv_pow,←pow_mul,←one_div]
    have hf' := frob_nonneg T
    gcongr
    exact le_self_pow₀ hN (by decide)
  rw [duration,div_le_iff₀ (exponent_pos k hj hl)]
  refine (Real.log_le_log (by positivity) hv).trans ?_
  apply le_mul_of_one_le_right (Real.log_nonneg hN)
  unfold exponent
  linarith only [speed_pos (max k 2) (add_nonneg hj hl)]

theorem width_limit (g : Diffuse P c) :
    Tendsto (fun i => width (P i)) atTop (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
  · simpa only [width,Real.sqrt_zero] using g.small.sqrt.sqrt
  filter_upwards [g.regular,g.growing.eventually (eventually_gt_atTop 0)] with i hi hn
  exact width_pos hi hn

theorem duration_top (g : Diffuse P c) (k : ℕ) (hj : 0 ≤ J) {L : ℝ} (hl : 0 ≤ L) :
    Tendsto (fun i => duration (P i) k J L) atTop atTop :=
  (Real.tendsto_log_atTop.comp (width_limit g).inv_tendsto_nhdsGT_zero).atTop_div_const
    (exponent_pos k hj hl)

theorem duration_error {T : Mat N} (hr : Regular T 0) (hn : 0 < N) (d : ℝ)
    (k : ℕ) (hj : 0 ≤ J) (ht : 0 ≤ duration T k J |d|) :
    error k J |d| (d • T) d (duration T k J |d|) =
      2 * prefactor |d| * |d| * width T := by
  have he := exponent_pos k hj (abs_nonneg d)
  have hw := width_pos hr hn
  rw [error,deviation_regular hr,major,abs_of_nonneg ht,duration,mul_div_cancel₀ _ he.ne',
    Real.exp_log (by positivity)]
  have hh := width_sq T
  calc
    _ = 2 * prefactor |d| * |d| * ((width T)⁻¹ * (Real.sqrt (frob T) / Real.sqrt N)) := by ring
    _ = _ := by rw [←hh];field_simp

theorem window_error (g : Diffuse P c) (d : ℝ) (k : ℕ) (hj : 0 ≤ J) :
    Tendsto (fun i => error k J |d| (d • P i) d (duration (P i) k J |d|))
      atTop (𝓝 0) := by
  have hh := (tendsto_nhdsWithin_iff.mp (width_limit g)).1.const_mul
    (2 * prefactor |d| * |d|)
  rw [mul_zero] at hh
  apply hh.congr'
  filter_upwards [g.regular,g.growing.eventually (eventually_gt_atTop 0),
    (duration_top g k hj (abs_nonneg d)).eventually (eventually_ge_atTop 0)] with i hi hn ht
  exact (duration_error hi hn d k hj ht).symm

end Squeezing.DiffuseSpin
