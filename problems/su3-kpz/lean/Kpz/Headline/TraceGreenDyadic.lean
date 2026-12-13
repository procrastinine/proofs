import Kpz.Headline.TraceGreenSignal
import Kpz.Headline.TraceSliceBand

/-!
# From the harmonic defect to a comparison of two consecutive widths

The change in the temporal reading includes the first rapidity
derivative. Its integrated weight grows linearly in the width, while
the corresponding bound for the spatial reading grows quadratically.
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

omit [NeZero d] in
lemma Green.Controlled.read_step {p : Response d} {E : ℝ}
    (hd : 2 ≤ d) (C : Cutoff) (he : 0 < e) (hn : 0 < N)
    (hm : 100*(d:ℝ) ≤ e*N) (hE : 0 ≤ E)
    (hx : |x| ≤ 2/e) (ht : |t| ≤ 1)
    (hf : Controlled p (e*N) (2*(e*N)) E) :
    |formula p C N (2*e) x t 0-formula p C N e x t 0| ≤ 1000*E*e*N^4 := by
  obtain ⟨h₁,h₂⟩ := hf.dyadic hd C hm hE
  simp only [formula,mul_zero,move_zero,mul_assoc (2:ℝ) e N]
  rw [add_sub_add_comm,←mul_sub,←mul_sub]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_mul,abs_mul,
    abs_of_pos (by positivity : 0 < N^2),abs_of_pos (by positivity : 0 < N^3)]
  calc
    _ ≤ 2/e*N^2*(312*E*(e*N)^2) + 1*N^3*(324*E*(e*N)) := by gcongr
    _ = 948*E*e*N^4 := by field_simp; ring
    _ ≤ _ := by gcongr; norm_num

omit [NeZero d] in
lemma Green.restrict {p : Response d} {E L : ℝ} (he : 0 < e) (hn : 0 < N)
    (hl : 2*L ≤ N/e^21)
    (h : ∀ (a : Jet.Plane d) (n : ℕ), e*N/2 ≤ (n:ℝ)+1 → (n:ℝ)+1 ≤ N/e^21 → ∀ u,
      |p.defect a n u| ≤ E*((n:ℝ)+1+|u|)^2) : Controlled p (e*N) L E :=
  fun n hn' hu a => h a n
    (le_trans (by linarith [mul_pos he hn] : e*N/2 ≤ e*N) hn') (hu.trans hl)

theorem Errors.dyadic (hd : 2 ≤ d) (hb : UniformBounds C d B)
    (he : 0 < e) (he' : e ≤ 1/4) (hn : 0 < N) (hm : 100*(d:ℝ) ≤ e*N)
    (hc : 0 ≤ c) (hc' : 1000*c*d*e ≤ c')
    (hx : |x| ≤ 2/e) (ht : |t| ≤ 1)
    (h : Errors J c e N M) :
    PhaseBound κ N M c' (read J C N (2*e) x t 0) (read J C N e x t 0) (e^16) := by
  have hd' : 2 ≤ (d:ℝ) := by exact_mod_cast hd
  have hm₁ : 4 ≤ e*N := by linarith
  have hm₂ : 4 ≤ 2*e*N := by linarith
  have h₀ : 2*(2*(e*N)) ≤ N/e^21 := by
    rw [le_div_iff₀ (by positivity)]
    have h₁ : 2*(2*(e*N)) ≤ N := by linarith [mul_le_mul_of_nonneg_right he' hn.le]
    exact (mul_le_of_le_one_right (by positivity) (pow_le_one₀ he.le
      (by linarith : e ≤ 1))).trans h₁
  have hc₀ := le_trans (show 0 ≤ 1000*c*d*e by positivity) hc'
  filter_upwards [h] with k hk
  intro hl hu
  refine ((read_test J hb hm₂ k x t 0).sub (read_test J hb hm₁ k x t 0)).abs_le
    (fun Z => ?_)
  have h₁ := Green.restrict he hn h₀ (hk hl hu Z)
  refine (h₁.read_step hd C he hn hm (by positivity) hx ht).trans ?_
  exact ((le_of_eq (by ring)).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc' (pow_nonneg hn.le 4))
      (sq_nonneg (Dk k)))).trans (le_add_of_nonneg_right (by positivity))

theorem StepBound.of_errors (hd : 10^250 ≤ d) (hc : Regular C d)
    (hk : 0 ≤ c) (hk' : 1000*c ≤ c') (hh : 0 < h) (hu : h < 1/4)
    (hx : |x| ≤ 2/h) (ht : |t| ≤ 1)
    (hE : ∀ e : ℝ, 0 < e → 2*e ≤ h → ∃ N, (2*d/e)^80000 ≤ N ∧
      Errors J (c*(h/e)^(1/4:ℝ)) e N (M*(h/e)^(1/4:ℝ))) :
    StepBound J C c' h M x t := by
  intro e he he'
  obtain ⟨N,hn,hf⟩ := hE e he he'
  have hs : e ≤ 1 := by linarith
  have hm := wide_scale hd he hs hn
  have hn' := zero_lt_one.trans_le (scale hd he hs hn)
  have h₂ : 2 ≤ d := (by norm_num : 2 ≤ (10:ℕ)^250).trans hd
  refine ⟨N,hn,hf.dyadic h₂ (uniform_bound (large hd) hc)
    he (by linarith) hn' hm (by positivity) ?_ (hx.trans ?_) ht⟩
  · unfold rate
    exact (le_of_eq (by ring)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hk' (Nat.cast_nonneg _)) he.le) (by positivity))
  exact div_le_div_of_nonneg_left (by norm_num) he (by linarith)

end Kpz.Headline.Static.Comparison
