import Kpz.ThermalState.TransferTests

/-!
# Choosing the width of the buffer

The leading transfer removes a fixed positive fraction of the mass.
An exponentially small correction is paid for each additional site of
support. First choose a width that makes the total cost smaller than
the removed fraction. Continuity then permits a strictly exponential
weight in the distance.
-/

noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Interval
namespace Kpz.ThermalState
open Kpz.Lax Kpz.LaxFamily Kpz.Setting Kpz.Yangian Finset
open Kpz.CurrentBound
variable {d n : ℕ} [NeZero d]

/-- The width and exponential rate used when iterating the transfer. -/
structure Buffer (M : ℝ) where
  s : ℕ
  q : ℝ
  one_le : 1 ≤ M
  positive : 0 < s
  rate : 1 < q
  small_rate : q ≤ 3/2
  small_error : 24 * transferError M * (1/2)^s ≤ commonMass M / 2
  absorb : (1 - commonMass M/2) * q^(2*s) ≤ 1

variable {M : ℝ}

theorem transferError_pos (hm : 1 ≤ M) : 0 < transferError M := by
  have hp := one_pos.trans_le hm
  unfold transferError testBound
  positivity

theorem buffer_exists (hm : 1 ≤ M) : Nonempty (Buffer M) := by
  have hp := commonMass_pos hm
  have h : Tendsto (fun s : ℕ => 24 * transferError M * (1/2)^s) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).const_mul
        (24 * transferError M)
  obtain ⟨s, hs, he⟩ := ((eventually_gt_atTop 0).and
    (h.eventually (gt_mem_nhds (by positivity : 0 < commonMass M/2)))).exists
  have h₁ : (1 - commonMass M/2) * (1:ℝ)^(2*s) < 1 := by rw [one_pow, mul_one]; linarith
  have hc : ContinuousAt (fun t : ℝ => (1 - commonMass M/2) * t^(2*s)) 1 := by fun_prop
  have hq₁ : ∀ᶠ q : ℝ in 𝓝[>] 1, (1-commonMass M/2) * q^(2*s) < 1 :=
    hc.continuousWithinAt.eventually (gt_mem_nhds h₁)
  have hq₂ : ∀ᶠ q : ℝ in 𝓝[>] 1, q < 3/2 :=
    (gt_mem_nhds (by norm_num : (1:ℝ) < 3/2)).filter_mono nhdsWithin_le_nhds
  have hq₀ : ∀ᶠ q : ℝ in 𝓝[>] 1, 1 < q := self_mem_nhdsWithin
  obtain ⟨q,hq,hq',hq''⟩ := (hq₀.and (hq₂.and hq₁)).exists
  exact ⟨⟨s,q,hm,hs,hq,hq'.le,he.le,hq''.le⟩⟩

namespace Buffer
variable (B : Buffer M)

theorem qpos : 0 < B.q := one_pos.trans B.rate

theorem enough : transferError M * (1/2)^B.s ≤ commonMass M := by
  linarith [B.small_error, commonMass_pos B.one_le]

/-- Total weighted cost charged to the increments of one test. -/
def total (n : ℕ) :=
  ∑ r ∈ Ico B.s n, LocalCut.cost M r * B.q^(B.s+(r+1))

theorem total_bound (n : ℕ) :
    B.total n ≤ 12 * transferError M * (1/2)^B.s * B.q^(2*B.s) := by
  have hp := B.qpos
  have he := transferError_pos B.one_le
  have hq : B.q/2 < 1 := by linarith [B.small_rate]
  have hs := geom_sum_Ico_le_of_lt_one (m := B.s) (n := n) (by positivity) hq
  have ht : (B.q/2)^B.s / (1-B.q/2) ≤ 4 * (B.q/2)^B.s := by
    rw [div_le_iff₀ (sub_pos.mpr hq)]
    nlinarith [mul_le_mul_of_nonneg_right B.small_rate (pow_nonneg (by positivity : 0 ≤ B.q/2) B.s)]
  calc
    _ = (2 * transferError M * B.q^(B.s+1)) * ∑ r ∈ Ico B.s n, (B.q/2)^r := by
      rw [total, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [LocalCut.cost, pow_add, pow_succ, pow_succ, div_pow, one_pow, div_pow]
      ring
    _ ≤ (2 * transferError M * B.q^(B.s+1)) * (4 * (B.q/2)^B.s) :=
      mul_le_mul_of_nonneg_left (hs.trans ht) (by positivity)
    _ = 8 * B.q * transferError M * (1/2)^B.s * B.q^(2*B.s) := by
      rw [pow_succ, div_pow, two_mul B.s, pow_add, div_pow, one_pow]
      ring
    _ ≤ _ := by gcongr; linarith [B.small_rate]

theorem contraction (n : ℕ) :
    (1-commonMass M) * B.q^(2*B.s) + 2 * B.total n ≤ 1 := by
  have he := B.total_bound n
  have ht := mul_le_mul_of_nonneg_right B.small_error (pow_nonneg B.qpos.le (2*B.s))
  linarith [B.absorb]

/-- Constant for the finitely many short distances. -/
def amplitude := 2 * testBound M * B.q^(2*B.s)

theorem amplitude_pos : 0 < B.amplitude :=
  mul_pos (mul_pos (by norm_num) (testBound_pos B.one_le)) (pow_pos B.qpos _)

end Buffer
end Kpz.ThermalState
