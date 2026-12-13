import Kpz.Headline.TraceGreenJoin
import Kpz.Profile.WaveUniformLarge

/-!
# The initial phase comparison

The outer cutoff lies twenty inverse powers of the step above
the lattice scale. This makes the remaining flux negligible even
at the innermost momentum of the annulus. Its logarithmic cost
depends only on the size of the step.
-/

noncomputable section

open Real Matrix Filter MeasureTheory ProbabilityTheory Set

namespace Kpz.Headline.Static.Comparison
open Kpz.Profile Kpz.Profile.Cut Kpz.Profile.Cut.Jet
open Kpz.Profile.Scatter Kpz.Profile.Scatter.Cell Kpz.Transport Kpz.LaxFamily

variable {Y : Type*} [MeasurableSpace Y] {κ : Kernel ℝ Y} [IsMarkovKernel κ]
  {d n : ℕ} [NeZero d] {S : Setting n d} {hS : IsDefiningSU S}
  {Q q : Matrix (Fin d) (Fin d) ℂ} {J : JointRows hS q Q κ}
  {C : Cutoff} {B k M N e c x t h c' : ℝ}

open Green


open Kpz.Profile.UniformColour.Certificate

private lemma outer_log (hh : 0 < h) (hn : 0 < N) (hl : 120 ≤ log (1/h)) :
    48000 + 390 * log (4*(N/h^20)/(h*N)) ≤ 9000*log (1/h) := by
  rw [show 4*(N/h^20)/(h*N) = 4*(1/h)^21 by field_simp,
    Real.log_mul (by norm_num) (by positivity),Real.log_pow]
  push_cast
  linarith only [hl, Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)]

omit [NeZero d] in
private lemma outer_tail (hd : 10^250 ≤ d) (hc : 1 ≤ c)
    (hh : 0 < h) (hu : h ≤ 1) (hn : 0 < N) (hl : 120 ≤ log (1/h))
    (hk : |k| ≤ π) (hk' : h^16/(2*N^2) ≤ |k|) :
    108000000*N^2/(h*(N/h^20)^2) ≤
      1000*c*log (1/h)*d*h*N^4*Dk k^2 := by
  have h₀ : h^16 ≤ 4*N^2*Dk k := by
    have ha : 1/2*|k| ≤ Dk k := (mul_le_mul_of_nonneg_right
      ((div_le_div_iff₀ (by norm_num : (0:ℝ) < 2) Real.pi_pos).mpr
        (by linarith [Real.pi_le_four] : 1*π ≤ 2*2)) (abs_nonneg k)).trans
      (Dk_ge_abs_jordan hk)
    rw [div_le_iff₀ (by positivity)] at hk'
    linarith only [hk',mul_le_mul_of_nonneg_left ha (sq_nonneg N)]
  have h₁ : h^32 ≤ 16*(N^4*Dk k^2) := by
    linarith only [pow_le_pow_left₀ (by positivity) h₀ 2]
  have h₂ : 108000000*16 ≤ 1000*c*log (1/h)*(d:ℝ) := by
    have ht := one_le_mul_of_one_le_of_one_le hc (show 1 ≤ log (1/h) by linarith)
    have h₃ := mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg d)
    linarith only [large hd,h₃]
  calc
    _ = 108000000*h^39 := by field_simp
    _ ≤ 108000000*(h^32*h) := by
      rw [←pow_succ]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hh.le hu
        (by decide : 33 ≤ 39)) (by norm_num)
    _ ≤ 108000000*(16*(N^4*Dk k^2)*h) := by gcongr
    _ ≤ _ := by
      linarith only [mul_le_mul_of_nonneg_right h₂ (by positivity : 0 ≤ N^4*Dk k^2*h)]

omit [NeZero d] in
private lemma lower_log (hd : 10^250 ≤ d) (hh : 0 < h) (hu : h ≤ 1/(16*d)) :
    120 ≤ log (1/h) := by
  have h₀ := (Threshold.of_nat hd).positive
  rw [le_div_iff₀ (by positivity)] at hu
  have h₁ : (d:ℝ) ≤ 1/h := (le_div_iff₀ hh).mpr (by linarith [mul_pos h₀ hh])
  exact (le_trans (by norm_num) (Large.log_bound (Threshold.of_nat hd))).trans
    (Real.log_le_log h₀ h₁)

lemma Errors.join (hd : 10^250 ≤ d) (hb : UniformBounds C d B) (hC : Derivatives C)
    (hc : 1 ≤ c) (hc' : 10^4*c*log (1/h) ≤ c')
    (hh : 0 < h) (hu : h ≤ 1/(16*d)) (hn : 0 < N) (hw : 100*(d:ℝ) ≤ h*N)
    (hE : Errors J c h N M) (x : ℝ) :
    PhaseBound κ N M (c'*d*h)
      (read J C N h (x+1/h) 0 0 + read J C N h (-1/h) 0 h) (read J C N h x (-1) 0)
      (h^16) := by
  have h₂ : 2 ≤ d := (by norm_num : 2 ≤ (10:ℕ)^250).trans hd
  have hu' : h ≤ 1/2 := hu.trans
    (one_div_le_one_div_of_le (by norm_num) (by linarith [one hd]))
  have hl := lower_log hd hh hu
  have hm : 4 ≤ h*N := by linarith [one hd]
  have h₀ : 0 ≤ c := by linarith
  have h₁ : 0 ≤ log (1/h) := by linarith
  have h₃ : 0 ≤ c' := (show 0 ≤ 10^4*c*log (1/h) by positivity).trans hc'
  have h₄ : h*N ≤ N/h^20 :=
    (mul_le_of_le_one_left hn.le (show h ≤ 1 by linarith)).trans
      (le_div_self hn.le (by positivity) (pow_le_one₀ hh.le (by linarith)))
  have h₅ : 2*(N/h^20) ≤ N/h^21 := by
    rw [pow_succ h 20]
    field_simp
    linarith
  filter_upwards [hE,ae_brillouin] with k hk hk'
  intro hlow hhigh
  let T := fun y t b => read_test J hb hm k y t b
  refine (((T (x+1/h) 0 0).add (T (-1/h) 0 h)).sub (T x (-1) 0)).abs_le (fun Z => ?_)
  have h₆ := Green.restrict hh hn h₅ (hk hlow hhigh Z)
  refine (h₆.join h₂ hC hw h₄ (by positivity) hh x).trans
    (le_trans ?_ (le_add_of_nonneg_right (by positivity)))
  have h₇ := outer_tail hd hc hh (by linarith) hn hl hk'.2 hlow
  have h₈ := mul_le_mul_of_nonneg_right (outer_log hh hn hl)
    (by positivity : 0 ≤ c*d*Dk k^2*h*N^4)
  have h₉ := mul_le_mul_of_nonneg_right hc'
    (by positivity : 0 ≤ (d:ℝ)*h*N^4*Dk k^2)
  linarith only [h₇,h₈,h₉]

theorem JoinBound.of_errors (hd : 10^250 ≤ d) (hc : Regular C d)
    (hC : Derivatives C) (hk : 1 ≤ c) (hk' : 10^4*c*log (1/h) ≤ c')
    (hh : 0 < h) (hu : h ≤ 1/(16*d)) (hn : (2*d/h)^80000 ≤ N)
    (hE : Errors J c h N M) (x : ℝ) :
    JoinBound J C c' h M x := by
  have hh' : h ≤ 1 := hu.trans (div_le_one (by positivity) |>.mpr (by linarith [one hd]))
  exact ⟨N,hn,hE.join hd (uniform_bound (large hd) hc) hC hk hk' hh hu
    (zero_lt_one.trans_le (scale hd hh hh' hn)) (wide_scale hd hh hh' hn) x⟩

end Kpz.Headline.Static.Comparison
