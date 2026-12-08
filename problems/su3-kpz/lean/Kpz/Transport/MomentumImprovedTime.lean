import Kpz.Transport.MomentumImproved
import Kpz.Transport.TimeWindows

/-! Improved constant-level statements for the second moment. -/
noncomputable section
open Real Matrix MeasureTheory Set Filter
open scoped Topology
namespace Kpz.Transport

open Kpz.Setting Kpz.ZeroMomentum
variable {d : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ}

theorem improvedConstant_gt_seven (hd : 2 ≤ d) : 7*csharp d < improvedConstant d := by
  let n := (d:ℝ)+1
  have hn : 3 ≤ n := by dsimp [n]; exact_mod_cast (show 3 ≤ d+1 by omega)
  have hnp : 0 < n := by linarith
  have h1 : ((2/3:ℝ)^((1:ℝ)/3))^3 = 2/3 := by rw [← Real.rpow_mul_natCast (by norm_num)]; norm_num
  have h4 : (n^((4:ℝ)/3))^3 = n^4 := by rw [← Real.rpow_mul_natCast hnp.le]; norm_num
  apply (pow_lt_pow_iff_left₀ (mul_nonneg (by norm_num) (csharp_pos d).le) (improvedConstant_pos d).le
    (n:=3) (by decide)).mp
  change (7*(1/(8*n^2)))^3 < ((2/3:ℝ)^((1:ℝ)/3)/(2*n^((4:ℝ)/3)))^3
  rw [div_pow,mul_pow 2,h1,h4]; field_simp
  have hsq := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 3) hn 2
  nlinarith only [mul_le_mul_of_nonneg_right hsq (show 0 ≤ n^4 by positivity),pow_pos hnp 4]

theorem momentum_improved_time_limsup (hd : 2 ≤ d) (hH : qᴴ = q) (h0 : q ≠ 0) (htr : trace q = 0)
    {a : ℝ} (ha : a < 11/36*improvedConstant d) :
    ∃ᶠ t : ℝ in atTop, a*t^((4:ℝ)/3) ≤ ∑' x : ℤ,(x:ℝ)^2*ct q t x := by
  obtain ⟨c,_,hX⟩ := exists_concrete_chainZero hd
  obtain ⟨X,_,_,hct⟩ := hX q hH h0 htr
  have h := second_moment_frequently_of_average X (T₀:=(3/2)*((d:ℝ)+1))
    (b:=11/12*improvedConstant d)
    (fun T ht => by simpa only [X2,hct] using momentum_improved_time_average hd hH h0 htr ht)
    (show a < (11/12*improvedConstant d)/3 by linarith)
  simpa only [X2,hct] using h

theorem momentum_improved_time_windows (hd : 2 ≤ d) :
    ∃ K C : ℝ, 1 ≤ K ∧ 0 ≤ C ∧ ∀ q : Matrix (Fin d) (Fin d) ℂ, qᴴ = q → q ≠ 0 → trace q = 0 →
    ∀ τ : ℝ, max (exp 1) ((3/2)*((d:ℝ)+1)) ≤ τ →
      ∃ t ∈ Icc τ (τ*K*exp (3*C*Phi (log τ))),
        11/72*improvedConstant d*t^((4:ℝ)/3) ≤ ∑' x : ℤ,(x:ℝ)^2*ct q t x := by
  have H := Kpz.Main.second_moment_window_of_average hd
    (b:=11/12*improvedConstant d) (mul_pos (by norm_num) (improvedConstant_pos d))
    (fun q hH h0 htr _ ht => momentum_improved_time_average hd hH h0 htr ht)
  simpa only [show 11/12*improvedConstant d/6 = 11/72*improvedConstant d by ring] using H

end Kpz.Transport
