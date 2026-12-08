import Kpz.Transport.MomentumImprovedTime
import Kpz.Transport.MomentumSharp
import Kpz.Transport.CutSum

noncomputable section
open Real Matrix Filter MeasureTheory Set
open scoped Topology ENNReal
namespace Kpz.Main

open Kpz.Rows Kpz.Setting Kpz.ZeroMomentum
open Kpz.Transport
variable {d : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ}

/-- Every neighborhood of zero frequency carries current spectral weight at zero wavevector. -/
theorem zero_momentum_current_mass_pos (hd : 2 ≤ d) (hH : qᴴ = q) (h0 : q ≠ 0)
    (ht : trace q = 0) {h : ℝ} (hh : 0 < h) : 0 < (Ik q 0).real (Icc (-h) h) := by
  obtain ⟨c,_,hX⟩ := exists_concrete_chainZero hd
  obtain ⟨X,hI,_,_⟩ := hX q hH h0 ht
  simpa only [Psi0,hI,measureReal_def] using dichotomy_zero_pos X hh

/-- Both series of the two-cut identity converge absolutely, including the signed spatial series. -/
theorem two_cuts_absolute (hH : qᴴ = q) (h0 : q ≠ 0) (ht : trace q = 0) (t : ℝ) :
    (∀ m : ℤ, Summable (fun x : ℤ => |cutWeight x m * ct q t x|) ∧
      cutCov q t m = ∑' x : ℤ, cutWeight x m * ct q t x) ∧
    Summable (fun m : ℤ => |cutCov q t m|) ∧
    HasSum (cutCov q t) (∑' x : ℤ, (x:ℝ)^2*ct q t x) := by
  have H := sum_cut_covariances hH h0 ht t
  refine ⟨fun m => ⟨?_, cut_covariance_formula hH h0 ht t m⟩,H.summable.abs,H⟩
  apply Summable.of_nonneg_of_le (fun _ => abs_nonneg _) _ ((swapBond d).ct_summable ht t)
  intro x
  unfold cutWeight
  rw [abs_mul,abs_of_nonneg (le_max_right _ _)]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  apply max_le <;> nlinarith [sq_abs (x:ℝ),sq_nonneg (|(x:ℝ)|-1),abs_nonneg (m:ℝ)]

/-- Spectral and time windows share the constant in the physical sharp estimates.
The assertion holds for both the original and the improved zero-momentum constant. -/
theorem explicit_rapidity_windows (hd : 2 ≤ d) :
    ∃ C L₀ : ℝ, 1 ≤ C ∧ 1 ≤ L₀ ∧ ∀ q : Matrix (Fin d) (Fin d) ℂ,
      qᴴ = q → q ≠ 0 → trace q = 0 → SharpEstimates d C L₀ q ∧
      ∀ c ∈ ({csharp d, improvedConstant d} : Set ℝ),
        (∀ h : ℝ, 0 < h → h < (c/(6*exp 1))^3 →
          ∃ v ∈ Icc h (h*((18*C/c)^3*exp (3*C*Phi (log (1/h))))), c/6*v^((2:ℝ)/3) ≤ psi (Ik q 0) v) ∧
        (∀ τ : ℝ, (72*exp 1/(11*c))^3 < τ →
          ∃ t ∈ Icc τ (τ*((432*C/(11*c))^3*exp (3*C*Phi (log τ)))),
            11/72*c*t^((4:ℝ)/3) ≤ clockMoment q t) := by
  obtain ⟨C,L₀,hC,hL₀,H⟩ := momentum_sharp_estimates hd
  refine ⟨C,L₀,hC,hL₀,fun q hH h0 ht => ?_⟩
  have E := H q hH h0 ht
  refine ⟨E,fun c hc => ?_⟩
  have hc' : c = csharp d ∨ c = improvedConstant d := by simpa using hc
  let n : ℝ := (d:ℝ)+1
  have hn : 1 ≤ n := by dsimp [n]; linarith [Nat.cast_nonneg (α:=ℝ) d]
  have hn0 := zero_lt_one.trans_le hn
  have hp : 0 < c := hc'.elim (fun e => e ▸ csharp_pos d) (fun e => e ▸ improvedConstant_pos d)
  have hcn : c ≤ 1/(2*n) := by
    rcases hc' with rfl | rfl
    · unfold csharp
      apply one_div_le_one_div_of_le (by positivity)
      change 2*n ≤ 8*n^2
      nlinarith [sq_nonneg (n-1)]
    · exact improvedConstant_le d
  have hc1 : c ≤ 1 := hcn.trans ((div_le_one (by positivity)).2 (by linarith))
  constructor
  · intro h hh hr
    have hcut : h ≤ 2/(3*n) := by
      have hy := div_le_self hp.le (by linarith [Real.one_le_exp (by norm_num : (0:ℝ) ≤ 1)] : 1 ≤ 6*exp 1)
      have hy0 : 0 ≤ c/(6*exp 1) := by positivity
      have hs := pow_le_pow_left₀ hy0 (hy.trans hc1) 2
      rw [one_pow] at hs
      have hcube : (c/(6*exp 1))^3 ≤ c := by
        calc _ ≤ 1*(c/(6*exp 1)) := by rw [pow_succ]; exact mul_le_mul_of_nonneg_right hs hy0
             _ ≤ c := by simpa using hy
      exact (hr.le.trans (hcube.trans hcn)).trans ((div_le_div_iff₀ (by positivity) (by positivity)).2 (by linarith))
    have hlo : c/h^((1:ℝ)/3) ≤ clippedCurrent (Ik q 0) h := by
      rcases hc' with rfl | rfl
      · exact momentum_clipped_lower hd hH h0 ht hh
          (hcut.trans ((div_le_one (by positivity)).2 (by linarith))) (by simp [Dk,hh.le])
      · have hlow := momentum_improved_constant hd hH h0 ht hh hcut
        exact hlow.1.trans hlow.2
    have hend (v : ℝ) (hv : 0 < v) (hve : v ≤ exp (-1)) :
        psi (Ik q 0) v ≤ C*v^((2:ℝ)/3)*exp (C*Phi (log (1/v))) := by
      let L := log (1/v)
      have vL : exp (-L) = v := by simp [L,Real.log_div,Real.exp_log hv]
      have hL : 1 ≤ L := by
        have he := (Real.log_le_log hv hve)
        rw [Real.log_exp] at he
        simp [L,Real.log_div]; linarith
      have H := (E.current 0 L hL (by simp [Window,Dk])).2
      rw [vL] at H
      have ev : exp (-(2/3:ℝ)*L) = v^((2:ℝ)/3) := by
        rw [← vL,← Real.exp_mul]; congr 1; ring
      simpa only [exp_add,ev,mul_assoc,L] using H
    obtain ⟨v,hv,hw⟩ := spectral_window_of_clipped (Ik_univ hH h0 ht 0) hp (hc1.trans hC) hh hr hlo hend
    refine ⟨v,⟨hv.1,?_⟩,hw⟩
    convert hv.2 using 1 <;> rw [mul_pow,← Real.exp_nat_mul] <;> ring_nf
  · intro τ hτ
    have he : 1 ≤ exp 1 := Real.one_le_exp (by norm_num)
    have hratio : max (exp 1) ((3/2)*n) ≤ 72*exp 1/(11*c) := by
      have hm := (le_div_iff₀ (by positivity)).1 hcn
      apply (le_div_iff₀ (by positivity)).2
      rw [max_mul_of_nonneg _ _ (by positivity)]
      apply max_le
      · nlinarith [mul_le_mul_of_nonneg_left hc1 (exp_pos 1).le]
      · nlinarith
    have hcube : 72*exp 1/(11*c) ≤ (72*exp 1/(11*c))^3 :=
      le_self_pow₀ (he.trans ((le_max_left _ _).trans hratio)) (by decide)
    have hlarge := hratio.trans (hcube.trans hτ.le)
    have hbl : 0 < (11/12:ℝ)*c := by positivity
    obtain ⟨t,htt,hx⟩ := explicit_window_of_average hd hH h0 ht hC hbl (by linarith : 11/12*c ≤ C)
      (fun s hs => (E.second s hs).2)
      (T₀ := (3/2)*n) (fun T hT => by
        rcases hc' with rfl | rfl
        · exact second_moment_time_average hd hH h0 ht (by linarith)
        · exact momentum_improved_time_average hd hH h0 ht hT) hlarge
    refine ⟨t,⟨htt.1,?_⟩,?_⟩
    · convert htt.2 using 1 <;> ring
    · change _ ≤ ∑' x : ℤ, (x:ℝ)^2*ct q t x
      convert hx using 1 <;> ring
end Kpz.Main
