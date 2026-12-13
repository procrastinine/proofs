import Kpz.Profile.WaveExchangeLog
import Kpz.Profile.WaveExchangeSize

/-!
# Explicit norm control on a short interval
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix Finset Filter Kpz.Lax Kpz.CurrentBound Kpz.LaxFamily
open scoped Matrix.Norms.L2Operator Topology Kronecker ComplexConjugate

namespace Kpz.Profile.Scatter

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  [Fintype κ] [DecidableEq κ] [Nonempty κ] {d a s t : ℕ}


open Real

namespace Chain

/-- A common interval for all exchange words of two equal rectangles. -/
def radius (d s : ℕ) := 1/(10*d*log (2*(s:ℝ)))^10

variable {L : List ℝ} {x : ℝ} {n : ℕ}

lemma log_lower (hs : 2 ≤ s) : 1 ≤ log (2*(s:ℝ)) := by
  have he : (2:ℝ) ≤ s := by exact_mod_cast hs
  rw [log_mul (by norm_num) (by positivity)]
  linarith only [Real.log_two_gt_d9,Real.log_le_log (by norm_num : (0:ℝ)<2) he]

lemma radius_bounds (hd : 2 ≤ d) (hs : d ≤ s) :
    0 < radius d s ∧ radius d s ≤ 1/2 ∧
    (radius d s)^2 * (4*log (2*(d:ℝ))) ≤ 1/16 := by
  have hu : (1:ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
  have hv := log_lower (hd.trans hs)
  have he : log (2*(d:ℝ)) ≤ log (2*(s:ℝ)) :=
    log_le_log (by positivity) (by gcongr)
  let B := 10*d*log (2*(s:ℝ))
  have hb : 10*log (2*(s:ℝ)) ≤ B := by unfold B; nlinarith
  have ht : 10 ≤ B := by linarith
  have hj : B ≤ B^10 := le_self_pow₀ (by linarith) (by decide)
  change 0 < 1/B^10 ∧ 1/B^10 ≤ 1/2 ∧ (1/B^10)^2 * (4*log (2*(d:ℝ))) ≤ 1/16
  refine ⟨by positivity,one_div_le_one_div_of_le (by norm_num) (by linarith),?_⟩
  rw [div_pow,one_pow,one_div,inv_mul_le_iff₀ (by positivity)]
  nlinarith only [hb,he,ht,hj,mul_le_mul_of_nonneg_right (show 10 ≤ B^10 by linarith)
    (by positivity : 0 ≤ B^10)]

lemma truncate_error (hd : 2 ≤ d) (hs : d ≤ s) (hn : 10*log (2*(s:ℝ)) ≤ n)
    (hL : L.length ≤ 2*(d*s)) (hg : ∀ z ∈ L, 1 ≤ |z|) (hx : |x| ≤ 1/2) :
    |approxLog n L x - log (value L x)| ≤ 1/16 := by
  have h₀ : (2:ℝ) ≤ s := by exact_mod_cast hd.trans hs
  have h₁ : (d:ℝ) ≤ s := by exact_mod_cast hs
  have h₂ : (L.length:ℝ) ≤ 2*((d:ℝ)*s) := by exact_mod_cast hL
  have he : (2*(s:ℝ))^5 ≤ (2:ℝ)^n := by
    rw [← Real.log_le_log_iff (by positivity) (by positivity),log_pow,log_pow]
    push_cast
    linarith only [hn,mul_le_mul_of_nonneg_left (show 1/2 ≤ log 2 by
      linarith only [Real.log_two_gt_d9]) (Nat.cast_nonneg (α := ℝ) n)]
  have ht := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) h₀ 3
  refine (approx_error n hg hx).trans ((div_le_iff₀ (by positivity)).mpr ?_)
  nlinarith only [he,h₂,mul_le_mul_of_nonneg_right h₁ (by positivity : 0 ≤ (s:ℝ)),
    mul_le_mul_of_nonneg_right ht (sq_nonneg (s:ℝ)),sq_nonneg (s:ℝ)]

private lemma arithmetic {D B x : ℝ} (hd : 1 ≤ D) (hb : 1 ≤ B) (hn : (n:ℝ)+1 ≤ 12*B)
    (hx : |x| ≤ 1/(10*D*B)^10) :
    4*(9*D^2*B)*((n:ℝ)+1)^3*|x|/(1/2-(-1/2)) ≤ 1/4 := by
  rw [show (1:ℝ)/2-(-1/2)=1 by norm_num,div_one]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hn _)
    (by positivity)) hx (abs_nonneg _) (by positivity)).trans ?_
  field_simp
  nlinarith only [one_le_mul_of_one_le_of_one_le (one_le_pow₀ hd (n := 8)) (one_le_pow₀ hb (n := 6))]

theorem small (hd : 2 ≤ d) (hs : d ≤ s) (hL : L.length ≤ 2*(d*s))
    (hg : ∀ z ∈ L, 1 ≤ |z|) (hb : ∀ y, |y| ≤ 1/2 →
      value L y ≤ exp (8*(d:ℝ)^2 * log (2*(s:ℝ)))) (hx : |x| ≤ radius d s) :
    value L x ≤ 2 := by
  let B := log (2*(s:ℝ))
  let n := ⌈10*B⌉₊
  have hB : 1 ≤ B := log_lower (hd.trans hs)
  have hD : (1:ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
  have hn : 10*B ≤ n := Nat.le_ceil _
  have hn' : (n:ℝ)+1 ≤ 12*B := by
    have he : (n:ℝ) < 10*B+1 := Nat.ceil_lt_add_one (by positivity)
    linarith
  have he {x : ℝ} := truncate_error (x := x) hd hs hn hL hg
  have bound (t : ℝ) (ht : t ∈ Set.Icc (-1/2:ℝ) (1/2)) :
      ‖(approxLog n L t:ℂ)‖ ≤ 9*(d:ℝ)^2*B := by
    have ht' : |t| ≤ 1/2 := abs_le.mpr (by simpa only [Set.mem_Icc,neg_div] using ht)
    have hv (y) (hy : |y| ≤ 1/2) : log (value L y) ≤ 8*(d:ℝ)^2*B :=
      (Real.log_le_iff_le_exp (value_pos hg (by linarith : |y| < 1))).mpr (hb _ hy)
    have hm := hv (-t) (by rwa [abs_neg])
    rw [value_neg,log_inv] at hm
    have hl := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hD (n := 2)) hB
    rw [Complex.norm_real,Real.norm_eq_abs,abs_le]
    constructor <;> linarith only [abs_le.mp (he ht'),hl,hm,hv t ht']
  have hx' := hx.trans (radius_bounds hd hs).2.1
  have h := (approx_poly n L).lipschitz_closed (by norm_num : (-1/2:ℝ)<1/2)
    bound (by rw [neg_div]; exact abs_le.mp hx') (by norm_num : (0:ℝ) ∈ Set.Icc (-1/2:ℝ) (1/2))
  rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,sub_zero] at h
  have hc := h.trans (arithmetic hD hB hn' hx)
  have hz := he (x := 0) (by norm_num)
  have h₀ : log (value L 0) = 0 := by
    have hq := congrArg Real.log (value_neg L 0)
    rw [neg_zero,Real.log_inv] at hq
    linarith
  rw [h₀,sub_zero] at hz
  refine (Real.log_le_log_iff (value_pos hg (by linarith : |x| < 1)) (by norm_num)).mp ?_
  linarith only [abs_le.mp (he hx'),abs_le.mp hc,abs_le.mp hz,Real.log_two_gt_d9]

end Chain


end Kpz.Profile.Scatter
