import Kpz.ThermalCurrent.ScalarBlock
import Kpz.ThermalCurrent.MarkedSeries
import Kpz.ThermalState.MarkMoment

/-!
# Bounds for the denominator and source at small frequency

The one-gate estimate costs the second moment of the physical block
length in the denominator. In the source it costs the second moment
of the survival probabilities. Neither quantity depends on the
register.
-/

noncomputable section
open Kpz.Setting Kpz.ThermalState.Block

namespace Kpz.ThermalCurrent.ScalarBlock

variable (L : Law)

theorem second : Summable fun n : ℕ => L.physicalWeight n * (n:ℝ)^2 :=
  (summable_nat_add_iff 1).mp (L.length_moment 2)

theorem residual_second : Summable fun n : ℕ => L.survival n * (n:ℝ)^2 := by
  obtain ⟨s,hs,hh,_⟩ := L.exponential
  have hp : 0 < s := by linarith
  let C := ∑' n, L.survival n * s^n
  have ht := summable_pow_mul_geometric_of_norm_lt_one 2 (r := s⁻¹)
    (by rw [Real.norm_of_nonneg (by positivity)]; exact inv_lt_one_of_one_lt₀ hs)
  refine (ht.mul_left C).of_nonneg_of_le (fun n =>
    mul_nonneg (L.survival_nonneg n) (sq_nonneg _)) (fun n => ?_)
  have hb : L.survival n * s^n ≤ C := hh.le_tsum n (fun j _ =>
    mul_nonneg (L.survival_nonneg _) (pow_nonneg hp.le _))
  have he := (le_div_iff₀ (pow_pos hp n)).mpr hb
  rw [inv_pow]
  exact (mul_le_mul_of_nonneg_right he (sq_nonneg (n:ℝ))).trans_eq (by rw [div_eq_mul_inv];ring)

def massCost := ∑' n : ℕ, L.physicalWeight n * (n:ℝ)^2

def tailCost := ∑' n : ℕ, L.survival n * (n:ℝ)^2

theorem massCost_nonneg : 0 ≤ massCost L :=
  tsum_nonneg fun _ => mul_nonneg (L.physical_nonneg _) (sq_nonneg _)

theorem tailCost_nonneg : 0 ≤ tailCost L :=
  tsum_nonneg fun _ => mul_nonneg (L.survival_nonneg _) (sq_nonneg _)

theorem phase_bound (k : ℝ) (n : ℕ) : ‖1 - ph k 1 ^ n‖ ≤ |k| * n := by
  rw [← ph_nat, norm_sub_rev, ph, Int.cast_natCast,
    show -(Complex.I * (k:ℂ) * (n:ℂ)) = Complex.I * ((-(k*(n:ℝ)):ℝ):ℂ) by push_cast; ring]
  simpa only [Real.norm_eq_abs, abs_neg, abs_mul, Nat.abs_cast] using
    Real.norm_exp_I_mul_ofReal_sub_one_le (x := -(k*n))

variable {K w k D : ℝ}

theorem weighted_phase (hw : 0 < w) (hk : |k| * w ≤ 1) (n : ℕ) {x : ℂ}
    (he : w * ‖1 - x‖ ≤ K * (n:ℝ)^2) :
    w * ‖1 - ph k 1 ^ n * x‖ ≤ (K+1) * (n:ℝ)^2 := by
  have h : ‖1 - ph k 1 ^ n * x‖ ≤ ‖1 - x‖ + |k| * n := by
    rw [show 1 - ph k 1 ^ n * x = ph k 1 ^ n * (1-x) + (1 - ph k 1 ^ n) by ring]
    refine (norm_add_le ..).trans (add_le_add ?_ (phase_bound k n))
    rw [norm_mul, norm_pow, norm_ph, one_pow, one_mul]
  have hn : (n:ℝ) ≤ (n:ℝ)^2 := by exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) _
  refine (mul_le_mul_of_nonneg_left h hw.le).trans ?_
  rw [mul_add, add_mul, one_mul, ← mul_assoc, mul_comm w |k|]
  exact add_le_add he ((mul_le_of_le_one_left (Nat.cast_nonneg n) hk).trans hn)

theorem sum_bound {f f₂ : ℕ → ℝ} {g : ℕ → ℂ} {a : ℝ} (hf : HasSum f a)
    (hg : Summable g) (hf₂ : Summable f₂)
    (hw : 0 ≤ w) (h : ∀ n : ℕ, w * ‖(f n:ℂ) - g n‖ ≤ K * f₂ n) :
    w * ‖(a:ℂ) - ∑' n, g n‖ ≤ K * ∑' n : ℕ, f₂ n := by
  have hs := (Complex.ofRealCLM.hasSum hf).sub hg.hasSum
  have ha : HasSum (fun n => w * ‖(f n:ℂ) - g n‖)
      (w * ∑' n, ‖(f n:ℂ) - g n‖) := hs.summable.norm.hasSum.mul_left _
  have hh : ‖(a:ℂ) - ∑' n, g n‖ ≤ ∑' n, ‖(f n:ℂ) - g n‖ :=
    hs.tsum_eq ▸ norm_tsum_le_tsum_norm hs.summable.norm
  exact (mul_le_mul_of_nonneg_left hh hw).trans (hasSum_le h ha (hf₂.hasSum.mul_left _))

theorem mono_term {p : ℝ} (hp : 0 ≤ p) {x : ℂ} (hx : w * ‖1 - x‖ ≤ K) :
    w * ‖(p:ℂ) - (p:ℂ) * x‖ ≤ K * p := by
  rw [← mul_one_sub, norm_mul, Complex.norm_of_nonneg hp, mul_left_comm, mul_comm K]
  exact mul_le_mul_of_nonneg_left hx hp

variable {L}

theorem denominator (hw : 0 < w) (hd : 0 < D) (hk : |k| * w ≤ 1)
    {e : ℕ → ℂ} (he : ∀ j, ‖e j‖ ≤ 1) (hg : Gap L e w D)
    (hl : ∀ j : ℕ, w * ‖1 - e j‖ ≤ K * (j+1:ℝ)^2) :
    w * ‖1 - (renewal he hg).transition hw hd (norm_ph k 1).le (linear he hg) 1‖ ≤
      (K+1) * massCost L := by
  let R := renewal he hg
  have hh := sum_bound (K := K+1) L.physical_mass
    (R.phase_series hw hd (norm_ph k 1).le 1) (second L) hw.le
  rw [Complex.ofReal_one] at hh
  refine hh (fun n => ?_)
  change w * ‖(L.physicalWeight n:ℂ) - (L.physicalWeight n:ℂ) *
    (ph k 1 ^ n * (e (n-1)*1))‖ ≤ _
  cases n with
  | zero => simp [Law.physicalWeight]
  | succ n =>
    have hx := weighted_phase hw hk (n+1) (x := e n) (by simpa using hl n)
    rw [Nat.add_sub_cancel, mul_one, mul_comm (L.physicalWeight _), ← mul_assoc (K+1)]
    exact mono_term (L.physical_nonneg (n+1)) hx

theorem source_step (hw : 0 < w) (hk : |k| * w ≤ 1)
    {E : ℕ → ℕ → ℂ} (he : ∀ j n, n ≤ j → ‖E j n‖ ≤ 1)
    (hl : ∀ j n, n ≤ j → w * ‖1 - E j n‖ ≤ K * (n:ℝ)^2) (n : ℕ) :
    w * ‖(L.survival n:ℂ) - ph k 1 ^ n • L.source E n‖ ≤
      (K+1) * (L.survival n * (n:ℝ)^2) := by
  have hs : HasSum (fun j => L.w (j+n)) (L.survival n) := by
    simpa only [Nat.add_comm n] using L.survival_mass n
  have ht : Summable (fun j => (L.w (j+n):ℂ) * E (j+n) n) := by
    refine Summable.of_norm_bounded hs.summable fun j => ?_
    rw [norm_mul, Complex.norm_of_nonneg (L.wpos _).le]
    exact mul_le_of_le_one_right (L.wpos _).le (he _ _ (by omega))
  have hh := sum_bound (K := (K+1)*(n:ℝ)^2) hs
    ((ht.hasSum.const_smul (ph k 1 ^ n)).summable) hs.summable hw.le
  rw [(ht.hasSum.const_smul (ph k 1 ^ n)).tsum_eq, hs.tsum_eq, mul_right_comm, mul_assoc] at hh
  refine hh (fun j => ?_)
  rw [smul_eq_mul, mul_left_comm]
  exact mono_term (L.wpos _).le (weighted_phase hw hk n (hl _ _ (by omega)))

theorem source_total (hw : 0 < w) (hk : |k| * w ≤ 1)
    {E : ℕ → ℕ → ℂ} (he : ∀ j n, n ≤ j → ‖E j n‖ ≤ 1)
    (hl : ∀ j n, n ≤ j → w * ‖1 - E j n‖ ≤ K * (n:ℝ)^2) :
    w * ‖((L.c⁻¹:ℝ):ℂ) - ∑' n, ph k 1 ^ n • L.source E n‖ ≤
      (K+1) * tailCost L := by
  have hs : HasSum L.survival L.c⁻¹ := by
    have ht := L.survival_summable.hasSum
    rwa [eq_inv_of_mul_eq_one_right L.survival_norm] at ht
  exact sum_bound hs (summable_phase (norm_ph k 1).le
    (L.source_bound he).1.norm).1.of_norm (residual_second L) hw.le (source_step hw hk he hl)

end Kpz.ThermalCurrent.ScalarBlock
