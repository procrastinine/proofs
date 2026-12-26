import Kpz.Singlet.Gauss.Profile
import Kpz.Singlet.Gauss.ByParts
import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv

/-!
# The Gaussian profile of the singlet-projector chains

For `d ≥ 3` and every Noether charge of the singlet-projector chain, the charge correlation on the scale
`√|t|` is Gaussian (thm:singlet-gauss, `singlet_gauss`): for every test function `f` with two derivatives and
sufficient decay, in particular for `f ∈ C²_c(ℝ)` and for Schwartz functions,

  `Σ_x f(x/√|t|) c_t(x) → E f(√(2𝒟) G)`,  `G ~ N(0, 1)`,

and `V(t)/(χ√|t|) → 2√(𝒟/π)` (`singlet_variance`), with `𝒟 = d_B/(2v²)` (`diffCoef`).

The correlation is half the second difference of the height function. A summation by parts and the
comparison of the height function with `E|r - 𝔑/v|` (`exists_height_compare`) turn the sum into the mean of
`f(𝔑/(v√t))`, with an explicit error (`exists_profile_compare`, `exists_profile_compare_compact`), and the
limit is the central limit theorem for the depth difference `𝔑` (`tendsto_depthLaw`).
-/

noncomputable section

open Filter Topology MeasureTheory ProbabilityTheory Kpz.Setting Kpz.Rows Kpz.TraceState Matrix
open scoped InnerProductSpace ComplexConjugate

namespace Kpz.Singlet

open Branch (chi chi_nonneg)

variable {d : ℕ} [NeZero d]

/-! ### The height function -/

section Height

variable {q : Matrix (Fin d) (Fin d) ℂ}

/-- `‖Q_r‖² = χ|r|`. -/
lemma norm_cutCharge_sq (hqH : qᴴ = q) (hq : trace q = 0) (r : ℤ) :
    ‖cutCharge (d := d) q r‖ ^ 2 = Kpz.CurrentBound.chi q * |(r : ℝ)| := by
  have hstep : ∀ r : ℤ, ‖cutCharge (d := d) q r‖ ^ 2 = ‖cutCharge (d := d) q (r - 1)‖ ^ 2 +
      Kpz.CurrentBound.chi q * (if r ≤ 0 then -1 else 1) := fun r => by
    rw [cutCharge_eq_sub_one_add, @norm_add_sq ℂ, inner_cutCharge_qv hqH hq, norm_qv_sq hqH hq]
    split_ifs
    · have e : RCLike.re (-((Kpz.CurrentBound.chi q : ℝ) : ℂ)) = -Kpz.CurrentBound.chi q := by simp
      rw [e]; ring
    · rw [map_zero]; ring
  refine Int.induction_on r ?_ (fun i ih => ?_) (fun i ih => ?_)
  · rw [cutCharge_zero]; simp
  · rw [hstep, add_sub_cancel_right, ih, ite_eq_right (by omega)]
    push_cast
    rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]; ring
  · have h := hstep (-(i : ℤ))
    rw [ih, ite_eq_left (by omega)] at h
    have e1 : |((-(i : ℤ) : ℤ) : ℝ)| = i := by push_cast; rw [abs_neg, abs_of_nonneg (by positivity)]
    have e2 : |((-(i : ℤ) - 1 : ℤ) : ℝ)| = i + 1 := by
      push_cast; rw [abs_of_nonpos (by linarith [Nat.cast_nonneg (α := ℝ) i])]; ring
    rw [e1] at h
    rw [e2]; linarith

/-- `0 ≤ h_t(r) ≤ 2h_t(0) + 2|r|`. -/
lemma height_bounds (η : Bond d) (hc : η.Conserves q) (hqH : qᴴ = q) (hq0 : q ≠ 0) (hq : trace q = 0) (t : ℝ)
    (r : ℤ) : 0 ≤ height η q t r ∧ height η q t r ≤ 2 * height η q t 0 + 2 * |(r : ℝ)| := by
  have hχ := Kpz.CurrentBound.chi_pos hqH hq0
  have h1 := norm_Nt_add_cutCharge_sq η hc hqH hq0 hq t r
  have h2 := norm_Nt_sq_eq_chi_mul_height_zero η hc hqH hq0 hq t
  have h3 := norm_cutCharge_sq (d := d) hqH hq r
  constructor
  · exact nonneg_of_mul_nonneg_right (h1 ▸ sq_nonneg _) hχ
  · refine le_of_mul_le_mul_left ?_ hχ
    rw [← h1]
    have h4 := norm_add_le (η.Nt q t) (cutCharge q r)
    have h5 := pow_le_pow_left₀ (norm_nonneg _) h4 2
    nlinarith [sq_nonneg (‖η.Nt q t‖ - ‖cutCharge (d := d) q r‖)]

lemma linGrowth_height (η : Bond d) (hc : η.Conserves q) (hqH : qᴴ = q) (hq0 : q ≠ 0) (hq : trace q = 0) (t : ℝ) :
    LinGrowth (height η q t) := by
  refine ⟨2 * height η q t 0 + 2, fun r => ?_⟩
  obtain ⟨h1, h2⟩ := height_bounds η hc hqH hq0 hq t r
  have h3 := (height_bounds η hc hqH hq0 hq t 0).1
  rw [abs_of_nonneg h1]
  nlinarith [abs_nonneg (r : ℝ), mul_nonneg h3 (abs_nonneg (r : ℝ))]

/-- `c_{-t}(x) = c_t(-x)`, for every bond. -/
lemma ct_neg_time (η : Bond d) (t : ℝ) (x : ℤ) : η.ct q (-t) x = η.ct q t (-x) := by
  unfold Bond.ct
  have e : ⟪qv q x, η.U (-t) (qv q 0)⟫_ℂ = conj ⟪qv q (-x), η.U t (qv q 0)⟫_ℂ := by
    have h1 : Sh (-x) (qv (d := d) q 0) = qv q (-x) := by rw [Sh_qv, zero_add]
    have h2 : Sh x (qv (d := d) q 0) = qv q x := by rw [Sh_qv, zero_add]
    rw [inner_conj_symm, ← η.inner_U_left, ← h2, η.U_Sh, ← h1, inner_Sh, neg_neg]
  rw [e, Complex.conj_re]

end Height

/-! ### Means over pairs of series -/

section Means

variable {L : ℕ}

omit [NeZero d] in
lemma hasSum_pairAvg (t : ℝ) {F : Config d L → Config d L → ℤ → ℝ} {S : Config d L → Config d L → ℝ}
    (h : ∀ w w', HasSum (F w w') (S w w')) :
    HasSum (fun r => pairAvg t fun w w' => F w w' r) (pairAvg t S) := by
  unfold pairAvg
  refine HasSum.div_const (hasSum_sum fun w _ => hasSum_sum fun w' _ => ?_) _
  exact (h w w').mul_left _

omit [NeZero d] in
/-- **Summation by parts for the profile**, when the products of `φ` with the translates of the error are summable. -/
theorem sum_profile_eq_of_summable {L : ℕ} (t : ℝ) (Y : Config d L → Config d L → ℝ) {h c φ : ℤ → ℝ}
    (hc : ∀ r, second h r = 2 * c r)
    (hs : ∀ s : ℤ, Summable fun r => φ r * (h (r + s) - pairAvg t fun w w' => |((r + s : ℤ) : ℝ) - Y w w'|)) :
    (Summable fun r => φ r * c r) ∧
    HasSum (fun r => (h r - pairAvg t fun w w' => |(r : ℝ) - Y w w'|) * second φ r)
      (2 * (∑' r, φ r * c r - pairAvg t fun w w' => interp φ (Y w w'))) := by
  obtain ⟨e, he⟩ : ∃ e : ℤ → ℝ, e = fun r => h r - pairAvg t fun w w' => |(r : ℝ) - Y w w'| := ⟨_, rfl⟩
  obtain ⟨s1, s2, h1⟩ := tsum_second_mul_of_summable (h := e) (φ := φ) (by rw [he]; exact hs)
  have h2 := hasSum_pairAvg t fun w w' => hasSum_mul_second_abs_sub φ (Y w w')
  have h3 : ∀ r : ℤ, second e r = 2 * c r - pairAvg t fun w w' => second (fun r => |(r : ℝ) - Y w w'|) r := fun r => by
    have e4 : (pairAvg t fun w w' => second (fun r => |(r : ℝ) - Y w w'|) r) =
        second (fun r => pairAvg t fun w w' => |(r : ℝ) - Y w w'|) r := by
      unfold second
      have e5 : (fun w w' : Config d L => |((r + 1 : ℤ) : ℝ) - Y w w'| - 2 * |(r : ℝ) - Y w w'| +
          |((r - 1 : ℤ) : ℝ) - Y w w'|) = fun w w' => |((r + 1 : ℤ) : ℝ) - Y w w'| +
            ((-2) * |(r : ℝ) - Y w w'| + |((r - 1 : ℤ) : ℝ) - Y w w'|) := by
        funext w w'; ring
      rw [e5, pairAvg_add, pairAvg_add, pairAvg_mul_left]; ring
    rw [e4, ← hc r, he]; unfold second; ring
  have h4 : ∀ r : ℤ, φ r * second e r + pairAvg t (fun w w' => φ r * second (fun r => |(r : ℝ) - Y w w'|) r) =
      2 * (φ r * c r) := fun r => by
    rw [pairAvg_mul_left, h3]; ring
  have h5 := (s2.hasSum.add h2).congr_fun fun r => (h4 r).symm
  have h6 : Summable fun r => φ r * c r :=
    (h5.summable.mul_left (1 / 2)).congr fun r => by ring
  refine ⟨h6, ?_⟩
  have h7 : 2 * ∑' r, φ r * c r = ∑' r, φ r * second e r + pairAvg t fun w w' => 2 * interp φ (Y w w') := by
    rw [← tsum_mul_left]; exact h5.tsum_eq
  have h8 : 2 * (∑' r, φ r * c r - pairAvg t fun w w' => interp φ (Y w w')) = ∑' r, e r * second φ r := by
    rw [mul_sub, h7, pairAvg_mul_left, h1]; ring
  rw [h8]
  have h9 := s1.hasSum
  rw [he] at h9 ⊢
  exact h9

omit [NeZero d] in
/-- **Summation by parts for the profile.** If `h` is the height function of `c`, then `Σ_r φ(r) c(r)` minus the
mean of the interpolation of `φ` at `Y` is half the sum of the second differences of `φ` against
`h(r) - E|r - Y|`. -/
theorem sum_profile_eq (hd : 0 < d) (t : ℝ) (Y : Config d L → Config d L → ℝ) {h c φ : ℤ → ℝ} (hh : LinGrowth h)
    (hc : ∀ r, second h r = 2 * c r) (hφ : CubeDecay φ) :
    HasSum (fun r => (h r - pairAvg t fun w w' => |(r : ℝ) - Y w w'|) * second φ r)
      (2 * (∑' r, φ r * c r - pairAvg t fun w w' => interp φ (Y w w'))) := by
  obtain ⟨K, hK0, hK⟩ := hh.nonneg_bound
  obtain ⟨M, hM⟩ : ∃ M, M = pairAvg t fun w w' => |Y w w'| := ⟨_, rfl⟩
  have hM0 : 0 ≤ M := by rw [hM]; exact pairAvg_nonneg hd t fun w w' => abs_nonneg _
  have hY : LinGrowth fun r => h r - pairAvg t fun w w' => |(r : ℝ) - Y w w'| := ⟨K + 1 + M, fun r => by
    have h1 : (pairAvg t fun w w' => |(r : ℝ) - Y w w'|) ≤ |(r : ℝ)| + M := by
      refine (pairAvg_mono t fun w w' => abs_sub (r : ℝ) (Y w w')).trans (le_of_eq ?_)
      rw [pairAvg_add, pairAvg_const hd, hM]
    have h2 : 0 ≤ pairAvg t fun w w' => |(r : ℝ) - Y w w'| := pairAvg_nonneg hd t fun w w' => abs_nonneg _
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg h2]
    nlinarith [hK r, abs_nonneg (r : ℝ), mul_nonneg hM0 (abs_nonneg (r : ℝ))]⟩
  exact (sum_profile_eq_of_summable t Y hc fun s => summable_mul_of_decay (hY.shift s) hφ).2

end Means

/-! ### The error of the profile -/

/-- The hypotheses on a charge of the singlet-projector chain (def:singlet). -/
structure IsCharge (J X : Matrix (Fin d) (Fin d) ℂ) : Prop where
  unitary : J ∈ unitaryGroup (Fin d) ℂ
  herm : Xᴴ = X
  ne_zero : X ≠ 0
  skew : Xᵀ * J = -(J * X)

namespace IsCharge

variable {J X : Matrix (Fin d) (Fin d) ℂ} (hX : IsCharge J X)

include hX

lemma traceless : trace X = 0 := trace_eq_zero_of_skew hX.unitary hX.skew

lemma conserves : (sBond J).Conserves X := sBond_conserves J X hX.herm hX.skew

lemma linGrowth (t : ℝ) : LinGrowth (height (sBond J) X t) :=
  linGrowth_height _ hX.conserves hX.herm hX.ne_zero hX.traceless t

lemma second_height (t : ℝ) (r : ℤ) : second (height (sBond J) X t) r = 2 * (sBond J).ct X t r :=
  height_second_diff _ hX.conserves hX.herm hX.ne_zero hX.traceless t r

/-- Time reversal: `c_{-t}(x) = c_t(x)`. -/
lemma ct_neg (t : ℝ) (x : ℤ) : (sBond J).ct X (-t) x = (sBond J).ct X t x := by
  rw [ct_neg_time, singlet_ct_neg hX.unitary hX.herm hX.ne_zero hX.skew]

end IsCharge

/-- The depth difference divided by the drift, `Y = 𝔑/v`. -/
def depY (n : ℕ) (w w' : Config d (2 * n)) : ℝ := ((dep w' n : ℝ) - dep w n) / vel d

omit [NeZero d] in
lemma abs_depY_le (hd : 3 ≤ d) (n : ℕ) (w w' : Config d (2 * n)) : |depY n w w'| ≤ 3 * n := by
  have hv3 := vel_ge_third hd
  have hv : 0 < vel d := by linarith
  unfold depY
  rw [abs_div, abs_of_pos hv, div_le_iff₀ hv]
  have h1 : (dep w n : ℝ) ≤ n := by exact_mod_cast dep_le w n
  have h2 : (dep w' n : ℝ) ≤ n := by exact_mod_cast dep_le w' n
  have h3 : (0 : ℝ) ≤ dep w n := Nat.cast_nonneg _
  have h4 : (0 : ℝ) ≤ dep w' n := Nat.cast_nonneg _
  have h5 : |(dep w' n : ℝ) - dep w n| ≤ n := by rw [abs_le]; constructor <;> linarith
  have h6 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  nlinarith

/-- The comparison of the height function with `E|r - Y|` for all `r`: beyond the cut the error is of order
`r²/n`. -/
theorem exists_height_error (hd : 3 ≤ d) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {J X : Matrix (Fin d) (Fin d) ℂ}, IsCharge J X → ∀ (t : ℝ) {n : ℕ}, profRate d * (1 + |t|) ≤ n → ∀ r : ℤ,
      (r.natAbs + 1 ≤ n → |height (sBond J) X t r - pairAvg (d := d) (L := 2 * n) t
          (fun w w' => |(r : ℝ) - depY n w w'|)| ≤ C * (1 + √|(r : ℝ)|)) ∧
      |height (sBond J) X t r - pairAvg (d := d) (L := 2 * n) t
          (fun w w' => |(r : ℝ) - depY n w w'|)| ≤ C * (1 + √|(r : ℝ)| + (r : ℝ) ^ 2 / n) := by
  obtain ⟨C₀, hC₀, h₀⟩ := exists_height_compare hd
  obtain ⟨_, C₁, _, _, hC₁, _, h₁⟩ := singlet_X1_bounds (d := d) hd
  refine ⟨C₀ + (2 * C₁ + 6), by positivity, ?_⟩
  intro J X hX t n hn r
  have hh0 := (h₁ J X hX.unitary hX.herm hX.ne_zero hX.skew t).1
  rw [← height_zero] at hh0
  have h3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have ht := abs_nonneg t
  have htn : 1 + |t| ≤ n := by unfold profRate at hn; nlinarith
  have hn0 : (0 : ℝ) < n := by linarith
  have hsr := Real.sqrt_nonneg |(r : ℝ)|
  have hq0 : 0 ≤ (r : ℝ) ^ 2 / n := by positivity
  have key : r.natAbs + 1 ≤ n → |height (sBond J) X t r - pairAvg (d := d) (L := 2 * n) t
      (fun w w' => |(r : ℝ) - depY n w w'|)| ≤ C₀ * (1 + √|(r : ℝ)|) := fun hr =>
    h₀ hX.unitary hX.herm hX.ne_zero hX.skew t hn hr
  refine ⟨fun hr => (key hr).trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity)), ?_⟩
  by_cases hr : r.natAbs + 1 ≤ n
  · refine (key hr).trans ?_
    have a1 : C₀ * (1 + √|(r : ℝ)|) ≤ C₀ * (1 + √|(r : ℝ)| + (r : ℝ) ^ 2 / n) :=
      mul_le_mul_of_nonneg_left (by linarith) hC₀
    refine a1.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  · have hrn : (n : ℝ) ≤ |(r : ℝ)| := by
      have : (n : ℤ) ≤ |r| := by rw [Int.abs_eq_natAbs]; omega
      have h' : ((n : ℤ) : ℝ) ≤ ((|r| : ℤ) : ℝ) := by exact_mod_cast this
      rwa [Int.cast_abs, Int.cast_natCast] at h'
    obtain ⟨b1, b2⟩ := height_bounds (sBond J) hX.conserves hX.herm hX.ne_zero hX.traceless t r
    have b3 : height (sBond J) X t 0 ≤ C₁ * |(r : ℝ)| := by
      refine hh0.trans (mul_le_mul_of_nonneg_left ?_ hC₁.le)
      refine le_trans ?_ (htn.trans hrn)
      rw [Real.sqrt_le_left (by positivity)]
      nlinarith
    have b4 : pairAvg (d := d) (L := 2 * n) t (fun w w' => |(r : ℝ) - depY n w w'|) ≤ 4 * |(r : ℝ)| := by
      rw [← pairAvg_const (d := d) (L := 2 * n) (by omega) t (4 * |(r : ℝ)|)]
      refine pairAvg_mono t fun w w' => ?_
      have := abs_sub (r : ℝ) (depY n w w')
      have := abs_depY_le hd n w w'
      linarith
    have b5 : 0 ≤ pairAvg (d := d) (L := 2 * n) t (fun w w' => |(r : ℝ) - depY n w w'|) :=
      pairAvg_nonneg (by omega) t fun w w' => abs_nonneg _
    have b6 : |(r : ℝ)| ≤ (r : ℝ) ^ 2 / n := by
      rw [le_div_iff₀ hn0, ← sq_abs, pow_two]
      exact mul_le_mul_of_nonneg_left hrn (abs_nonneg _)
    have b7 : |height (sBond J) X t r - pairAvg (d := d) (L := 2 * n) t
        (fun w w' => |(r : ℝ) - depY n w w'|)| ≤ (2 * C₁ + 6) * |(r : ℝ)| := by
      rw [abs_le]; constructor <;> nlinarith [abs_nonneg (r : ℝ)]
    calc _ ≤ (2 * C₁ + 6) * |(r : ℝ)| := b7
      _ ≤ (2 * C₁ + 6) * (1 + √|(r : ℝ)| + (r : ℝ) ^ 2 / n) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)

/-! ### Test functions -/

/-- Test functions on the line: `f` has the first and second derivatives `f'` and `f''`, and
`|f| ≤ K (1 + |x|)⁻³`, `|f'| ≤ K`, `|f''| ≤ K (1 + |x|)⁻⁴`. -/
structure IsTest (f f' f'' : ℝ → ℝ) (K : ℝ) : Prop where
  deriv₁ : ∀ x, HasDerivAt f (f' x) x
  deriv₂ : ∀ x, HasDerivAt f' (f'' x) x
  bound₀ : ∀ x, |f x| ≤ K / (1 + |x|) ^ 3
  bound₁ : ∀ x, |f' x| ≤ K
  bound₂ : ∀ x, |f'' x| ≤ K / (1 + |x|) ^ 4

lemma IsTest.nonneg {f f' f'' : ℝ → ℝ} {K : ℝ} (h : IsTest f f' f'' K) : 0 ≤ K := (abs_nonneg _).trans (h.bound₁ 0)

lemma IsTest.continuous {f f' f'' : ℝ → ℝ} {K : ℝ} (h : IsTest f f' f'' K) : Continuous f :=
  continuous_iff_continuousAt.2 fun x => (h.deriv₁ x).continuousAt

/-- Two terms of the error, for a second difference of the size of a test function. -/
private lemma term_bound {C K Λ r n : ℝ} (hC : 0 ≤ C) (hK : 0 ≤ K) (hΛ : 1 ≤ Λ) (hn : Λ ^ 2 ≤ n) (hr : 0 ≤ r) :
    C * (1 + √r + r ^ 2 / n) * (16 * K / Λ ^ 2 / (1 + r / Λ) ^ 4) ≤
      32 * C * K * (√Λ / Λ ^ 2) * (1 / (1 + r / Λ) ^ 2) := by
  have hΛ0 : 0 < Λ := by linarith
  obtain ⟨u, hu⟩ : ∃ u, u = r / Λ := ⟨_, rfl⟩
  have hu0 : 0 ≤ u := by rw [hu]; positivity
  have hs1 : 1 ≤ √Λ := Real.one_le_sqrt.2 hΛ
  have e1 : √r = √Λ * √u := by
    rw [← Real.sqrt_mul hΛ0.le, hu, mul_div_cancel₀ _ hΛ0.ne']
  have e2 : r ^ 2 / n ≤ u ^ 2 := by
    rw [hu, div_pow]; exact div_le_div_of_nonneg_left (by positivity) (by positivity) hn
  have e3 : √u ≤ 1 + u := by
    rw [Real.sqrt_le_left (by positivity)]; nlinarith
  have e4 : 1 + √r + r ^ 2 / n ≤ 2 * √Λ * (1 + u) ^ 2 := by
    rw [e1]
    have h1 : √Λ * √u ≤ √Λ * (1 + u) := mul_le_mul_of_nonneg_left e3 (by positivity)
    have h2 : u ^ 2 ≤ √Λ * u ^ 2 := le_mul_of_one_le_left (by positivity) hs1
    nlinarith [mul_nonneg (by positivity : 0 ≤ √Λ) hu0, mul_nonneg (by positivity : 0 ≤ √Λ) (sq_nonneg u)]
  rw [← hu]
  calc C * (1 + √r + r ^ 2 / n) * (16 * K / Λ ^ 2 / (1 + u) ^ 4)
      ≤ C * (2 * √Λ * (1 + u) ^ 2) * (16 * K / Λ ^ 2 / (1 + u) ^ 4) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left e4 hC) (by positivity)
    _ = _ := by field_simp; ring

/-- **Profile and depth difference** (lem:profile-comparison (ii), for test functions on the whole line). There is
a constant `C`, the same for all charges, such that for `1 ≤ Λ`, `Λ² ≤ n` and `n ≥ 80 d (1 + |t|)`

  `|Σ_x f(x/Λ) c_t(x) - E f(𝔑/(vΛ))| ≤ C K Λ^{-1/2}`. -/
theorem exists_profile_compare (hd : 3 ≤ d) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {J X : Matrix (Fin d) (Fin d) ℂ}, IsCharge J X → ∀ {f f' f'' : ℝ → ℝ} {K : ℝ}, IsTest f f' f'' K →
      ∀ (t : ℝ) {n : ℕ} {Λ : ℝ}, profRate d * (1 + |t|) ≤ n → 1 ≤ Λ → Λ ^ 2 ≤ n →
        |∑' x : ℤ, f ((x : ℝ) / Λ) * (sBond J).ct X t x -
          pairAvg (d := d) (L := 2 * n) t (fun w w' => f (depY n w w' / Λ))| ≤ C * K / √Λ := by
  obtain ⟨C, hC, hcmp⟩ := exists_height_error hd
  refine ⟨48 * C + 1, by positivity, ?_⟩
  intro J X hX f f' f'' K hf t n Λ hn hΛ hΛn
  have hΛ0 : 0 < Λ := by linarith
  have hK := hf.nonneg
  have hs1 : 1 ≤ √Λ := Real.one_le_sqrt.2 hΛ
  have hs2 : √Λ * √Λ = Λ := Real.mul_self_sqrt hΛ0.le
  obtain ⟨φ, hφ⟩ : ∃ φ : ℤ → ℝ, φ = fun r : ℤ => f ((r : ℝ) / Λ) := ⟨_, rfl⟩
  have hφd : CubeDecay φ := by rw [hφ]; exact cubeDecay_scale hf.bound₀ hΛ
  have hsum := sum_profile_eq (by omega) t (depY (d := d) n) (hX.linGrowth t) (hX.second_height t) hφd
  obtain ⟨hs, hsle⟩ := tsum_inv_sq_le hΛ
  -- the sum over the lattice
  have hterm : ∀ r : ℤ, ‖(height (sBond J) X t r - pairAvg (d := d) (L := 2 * n) t
      fun w w' => |(r : ℝ) - depY n w w'|) * second φ r‖ ≤
        32 * C * K * (√Λ / Λ ^ 2) * (1 / (1 + |(r : ℝ)| / Λ) ^ 2) := fun r => by
    rw [Real.norm_eq_abs, abs_mul]
    have b1 := (hcmp hX t hn r).2
    have b2 := abs_second_scale_le hf.deriv₁ hf.deriv₂ hf.bound₂ hΛ r
    rw [← hφ] at b2
    rw [← sq_abs (r : ℝ)] at b1
    exact (mul_le_mul b1 b2 (abs_nonneg _) (by positivity)).trans
      (term_bound hC hK hΛ hΛn (abs_nonneg (r : ℝ)))
  have h1 := tsum_of_norm_bounded (hs.hasSum.mul_left (32 * C * K * (√Λ / Λ ^ 2))) hterm
  rw [hsum.tsum_eq, Real.norm_eq_abs, abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2)] at h1
  have h2 : 32 * C * K * (√Λ / Λ ^ 2) * ∑' r : ℤ, 1 / (1 + |(r : ℝ)| / Λ) ^ 2 ≤ 96 * C * K / √Λ := by
    refine (mul_le_mul_of_nonneg_left hsle (by positivity)).trans (le_of_eq ?_)
    have hs0 : √Λ ≠ 0 := by positivity
    have e : √Λ / Λ ^ 2 * (3 * Λ) = 3 / √Λ := by
      obtain ⟨s, hs⟩ : ∃ s, s = √Λ := ⟨_, rfl⟩
      rw [← hs] at hs0 hs2 ⊢
      rw [← hs2]; field_simp
    rw [mul_assoc, e]; ring
  -- the interpolation
  have h3 : |pairAvg (d := d) (L := 2 * n) t (fun w w' => interp φ (depY n w w')) -
      pairAvg (d := d) (L := 2 * n) t (fun w w' => f (depY n w w' / Λ))| ≤ K / Λ := by
    have b : ∀ w w', |interp φ (depY (d := d) n w w') - f (depY n w w' / Λ)| ≤ K / Λ := fun w w' => by
      rw [hφ]; exact abs_interp_sub_le hf.deriv₁ hf.bound₁ hΛ0 _
    have hc := pairAvg_const (d := d) (L := 2 * n) (by omega) t (K / Λ)
    rw [abs_sub_le_iff]
    constructor
    · rw [sub_le_iff_le_add', ← hc, ← pairAvg_add]
      exact pairAvg_mono t fun w w' => by linarith [(abs_le.1 (b w w')).2]
    · rw [sub_le_iff_le_add', ← hc, ← pairAvg_add]
      exact pairAvg_mono t fun w w' => by linarith [(abs_le.1 (b w w')).1]
  have h4 : K / Λ ≤ K / √Λ := div_le_div_of_nonneg_left hK (by positivity) (by nlinarith)
  have h5 : ∑' r, φ r * (sBond J).ct X t r = ∑' x : ℤ, f ((x : ℝ) / Λ) * (sBond J).ct X t x := by rw [hφ]
  rw [h5] at h1
  have h6 := abs_sub_le (∑' x : ℤ, f ((x : ℝ) / Λ) * (sBond J).ct X t x)
    (pairAvg (d := d) (L := 2 * n) t (fun w w' => interp φ (depY n w w')))
    (pairAvg (d := d) (L := 2 * n) t (fun w w' => f (depY n w w' / Λ)))
  have h7 : (48 * C + 1) * K / √Λ = 96 * C * K / √Λ / 2 + K / √Λ := by ring
  rw [h7]
  linarith

/-- **Profile and depth difference** (lem:profile-comparison (ii), as in the manuscript). For `f` with support in
`[-a, a]`, `|f'| ≤ K₁`, `|f''| ≤ K₂`, `n ≥ 80 d (1 + |t|)` and `1 ≤ Λ ≤ n/(2a+2)`

  `|Σ_x f(x/Λ) c_t(x) - E f(𝔑/(vΛ))| ≤ C (1+a)^{3/2} K₂ Λ^{-1/2} + K₁ Λ⁻¹`. -/
theorem exists_profile_compare_compact (hd : 3 ≤ d) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {J X : Matrix (Fin d) (Fin d) ℂ}, IsCharge J X → ∀ {f f' f'' : ℝ → ℝ} {a K₁ K₂ : ℝ}, 0 ≤ a →
      (∀ x, HasDerivAt f (f' x) x) → (∀ x, HasDerivAt f' (f'' x) x) → (∀ x, a < |x| → f x = 0) →
      (∀ x, |f' x| ≤ K₁) → (∀ x, |f'' x| ≤ K₂) →
      ∀ (t : ℝ) {n : ℕ} {Λ : ℝ}, profRate d * (1 + |t|) ≤ n → 1 ≤ Λ → Λ * (2 * a + 2) ≤ n →
        |∑' x : ℤ, f ((x : ℝ) / Λ) * (sBond J).ct X t x -
          pairAvg (d := d) (L := 2 * n) t (fun w w' => f (depY n w w' / Λ))| ≤
          C * (1 + a) ^ (3 / 2 : ℝ) * K₂ / √Λ + K₁ / Λ := by
  obtain ⟨C, hC, hcmp⟩ := exists_height_error hd
  refine ⟨3 * C, by positivity, ?_⟩
  intro J X hX f f' f'' a K₁ K₂ ha h1 h2 hsupp hK₁ hK₂ t n Λ hn hΛ hΛn
  have hΛ0 : 0 < Λ := by linarith
  have hK₁0 : 0 ≤ K₁ := (abs_nonneg _).trans (hK₁ 0)
  have hK₂0 : 0 ≤ K₂ := (abs_nonneg _).trans (hK₂ 0)
  obtain ⟨φ, hφ⟩ : ∃ φ : ℤ → ℝ, φ = fun r : ℤ => f ((r : ℝ) / Λ) := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R, R = (1 + a) * Λ := ⟨_, rfl⟩
  have hR1 : 1 ≤ R := by rw [hR]; nlinarith
  have hRn : R ≤ n / 2 := by rw [hR]; linarith
  have hφ0 : ∀ r : ℤ, a * Λ < |(r : ℝ)| → φ r = 0 := fun r hr => by
    rw [hφ]; refine hsupp _ ?_
    rw [abs_div, abs_of_pos hΛ0, lt_div_iff₀ hΛ0]; exact hr
  have hφs : ∀ r : ℤ, R < |(r : ℝ)| → second φ r = 0 := fun r hr => by
    have h3 : a * Λ + 1 < |(r : ℝ)| := by rw [hR] at hr; nlinarith
    have e1 : a * Λ < |((r + 1 : ℤ) : ℝ)| := by
      push_cast
      have := abs_sub_abs_le_abs_sub (r : ℝ) (-1)
      rw [abs_neg, abs_one, sub_neg_eq_add] at this; linarith
    have e2 : a * Λ < |((r - 1 : ℤ) : ℝ)| := by
      push_cast
      have := abs_sub_abs_le_abs_sub (r : ℝ) 1
      rw [abs_one] at this; linarith
    rw [second, hφ0 _ e1, hφ0 r (by linarith), hφ0 _ e2]; ring
  -- `φ` has finite support, and so decays
  have hφd : CubeDecay φ := by
    have hf : ∀ x, |f x| ≤ K₁ * (|x| + (a + 1)) := fun x => by
      have hlip := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := Set.univ) (f := f) (f' := f')
        (fun x _ => (h1 x).hasDerivWithinAt) (fun x _ => hK₁ x) convex_univ (Set.mem_univ (a + 1)) (Set.mem_univ x)
      rw [hsupp (a + 1) (by rw [abs_of_nonneg (by linarith)]; linarith), sub_zero, Real.norm_eq_abs,
        Real.norm_eq_abs] at hlip
      refine hlip.trans (mul_le_mul_of_nonneg_left ?_ hK₁0)
      have := abs_sub x (a + 1)
      rwa [abs_of_nonneg (by linarith : 0 ≤ a + 1)] at this
    refine ⟨K₁ * (2 * a + 1) * (1 + a * Λ) ^ 3, fun r => ?_⟩
    by_cases hr : a * Λ < |(r : ℝ)|
    · rw [hφ0 r hr, abs_zero]; positivity
    · rw [not_lt] at hr
      rw [le_div_iff₀ (by positivity)]
      have h3 : |φ r| ≤ K₁ * (2 * a + 1) := by
        rw [hφ]
        refine (hf _).trans (mul_le_mul_of_nonneg_left ?_ hK₁0)
        rw [abs_div, abs_of_pos hΛ0]
        have : |(r : ℝ)| / Λ ≤ a := by rw [div_le_iff₀ hΛ0]; exact hr
        linarith
      exact mul_le_mul h3 (pow_le_pow_left₀ (by positivity) (by linarith) 3) (by positivity) (by positivity)
  have hsum := sum_profile_eq (by omega) t (depY (d := d) n) (hX.linGrowth t) (hX.second_height t) hφd
  -- the sum over the lattice is finite
  obtain ⟨m, hm⟩ : ∃ m : ℤ, m = ⌊R⌋ := ⟨_, rfl⟩
  have hmR : (m : ℝ) ≤ R := by rw [hm]; exact Int.floor_le R
  have hout : ∀ r ∉ Finset.Icc (-m) m, (height (sBond J) X t r - pairAvg (d := d) (L := 2 * n) t
      fun w w' => |(r : ℝ) - depY n w w'|) * second φ r = 0 := fun r hr => by
    rw [hφs r ?_, mul_zero]
    by_contra h
    rw [not_lt] at h
    refine hr (Finset.mem_Icc.2 (abs_le.1 ?_))
    rw [hm, Int.le_floor, Int.cast_abs]; exact h
  have hin : ∀ r ∈ Finset.Icc (-m) m, ‖(height (sBond J) X t r - pairAvg (d := d) (L := 2 * n) t
      fun w w' => |(r : ℝ) - depY n w w'|) * second φ r‖ ≤ C * (2 * √R) * (K₂ / Λ ^ 2) := fun r hr => by
    have hr' : |r| ≤ m := abs_le.2 (Finset.mem_Icc.1 hr)
    have hrR : |(r : ℝ)| ≤ R := by
      have : ((|r| : ℤ) : ℝ) ≤ m := by exact_mod_cast hr'
      rw [Int.cast_abs] at this; linarith
    have hrn : r.natAbs + 1 ≤ n := by
      have h3 : ((r.natAbs : ℤ) : ℝ) + 1 ≤ n := by
        rw [← Int.abs_eq_natAbs, Int.cast_abs]; linarith
      exact_mod_cast h3
    have hs1 : 1 ≤ √R := Real.one_le_sqrt.2 hR1
    rw [Real.norm_eq_abs, abs_mul]
    refine mul_le_mul (((hcmp hX t hn r).1 hrn).trans (mul_le_mul_of_nonneg_left ?_ hC)) ?_ (abs_nonneg _)
      (by positivity)
    · have := Real.sqrt_le_sqrt hrR; linarith
    · obtain ⟨ξ, _, e⟩ := exists_second_eq h1 h2 ((r : ℝ) / Λ) (inv_pos.2 hΛ0)
      have e2 : second φ r = Λ⁻¹ ^ 2 * f'' ξ := by
        rw [← e, second, hφ]; push_cast
        rw [add_div, sub_div, one_div]
      rw [e2, abs_mul, abs_of_nonneg (by positivity), inv_pow, div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left (hK₂ ξ) (by positivity)
  have h3 : ‖∑' r : ℤ, (height (sBond J) X t r - pairAvg (d := d) (L := 2 * n) t
      fun w w' => |(r : ℝ) - depY n w w'|) * second φ r‖ ≤ 3 * R * (C * (2 * √R) * (K₂ / Λ ^ 2)) := by
    rw [tsum_eq_sum hout]
    refine (norm_sum_le_of_le _ hin).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, Int.card_Icc]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have hm0 : 0 ≤ m := by rw [hm]; exact Int.floor_nonneg.2 (by linarith)
    have h4 : (((m + 1 - -m).toNat : ℤ) : ℝ) = 2 * m + 1 := by
      rw [Int.toNat_of_nonneg (by omega)]; push_cast; ring
    have h5 : ((m + 1 - -m).toNat : ℝ) = 2 * m + 1 := by exact_mod_cast h4
    rw [h5]; linarith
  rw [hsum.tsum_eq, Real.norm_eq_abs, abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2)] at h3
  -- the constants
  have h4 : R * √R = (1 + a) ^ (3 / 2 : ℝ) * (Λ * √Λ) := by
    have h5 : (1 + a) ^ (3 / 2 : ℝ) = (1 + a) * √(1 + a) := by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add (by linarith), Real.rpow_one, Real.sqrt_eq_rpow]
    rw [h5, hR, Real.sqrt_mul (by linarith)]; ring
  have h6 : 3 * R * (C * (2 * √R) * (K₂ / Λ ^ 2)) = 2 * (3 * C * (1 + a) ^ (3 / 2 : ℝ) * K₂ / √Λ) := by
    have h7 : √Λ * √Λ = Λ := Real.mul_self_sqrt hΛ0.le
    have h8 : 0 < √Λ := Real.sqrt_pos.2 hΛ0
    calc 3 * R * (C * (2 * √R) * (K₂ / Λ ^ 2)) = 6 * C * (R * √R) * K₂ / Λ ^ 2 := by ring
      _ = 6 * C * (1 + a) ^ (3 / 2 : ℝ) * K₂ * (√Λ / Λ) := by rw [h4]; field_simp
      _ = 6 * C * (1 + a) ^ (3 / 2 : ℝ) * K₂ * (1 / √Λ) := by
          congr 1; rw [div_eq_div_iff hΛ0.ne' h8.ne', h7, one_mul]
      _ = _ := by ring
  rw [h6] at h3
  -- the interpolation
  have h9 : |pairAvg (d := d) (L := 2 * n) t (fun w w' => interp φ (depY n w w')) -
      pairAvg (d := d) (L := 2 * n) t (fun w w' => f (depY n w w' / Λ))| ≤ K₁ / Λ := by
    have b : ∀ w w', |interp φ (depY (d := d) n w w') - f (depY n w w' / Λ)| ≤ K₁ / Λ := fun w w' => by
      rw [hφ]; exact abs_interp_sub_le h1 hK₁ hΛ0 _
    have hc := pairAvg_const (d := d) (L := 2 * n) (by omega) t (K₁ / Λ)
    rw [abs_sub_le_iff]
    constructor
    · rw [sub_le_iff_le_add', ← hc, ← pairAvg_add]
      exact pairAvg_mono t fun w w' => by linarith [(abs_le.1 (b w w')).2]
    · rw [sub_le_iff_le_add', ← hc, ← pairAvg_add]
      exact pairAvg_mono t fun w w' => by linarith [(abs_le.1 (b w w')).1]
  have h10 : ∑' r, φ r * (sBond J).ct X t r = ∑' x : ℤ, f ((x : ℝ) / Λ) * (sBond J).ct X t x := by rw [hφ]
  rw [h10] at h3
  have h11 := abs_sub_le (∑' x : ℤ, f ((x : ℝ) / Λ) * (sBond J).ct X t x)
    (pairAvg (d := d) (L := 2 * n) t (fun w w' => interp φ (depY n w w')))
    (pairAvg (d := d) (L := 2 * n) t (fun w w' => f (depY n w w' / Λ)))
  linarith

/-! ### The limit -/

/-- The half length of the chain at time `t`. -/
def profN (d : ℕ) [NeZero d] (t : ℝ) : ℕ := ⌈max (profRate d) (depthRate d) * (1 + t)⌉₊

lemma profN_spec (hd : 3 ≤ d) : ∃ A : ℝ, 1 ≤ A ∧ ∀ t : ℝ, 1 ≤ t →
    profRate d * (1 + |t|) ≤ profN d t ∧ 3 * t ≤ profN d t ∧ (profN d t : ℝ) + 1 ≤ A * t := by
  obtain ⟨R, hR⟩ : ∃ R, R = max (profRate d) (depthRate d) := ⟨_, rfl⟩
  have h3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have h5 : profRate d ≤ R := by rw [hR]; exact le_max_left _ _
  have hR1 : 3 ≤ R := le_trans (by unfold profRate; linarith) h5
  refine ⟨2 * R + 2, by linarith, fun t ht => ?_⟩
  have h1 : R * (1 + t) ≤ profN d t := by unfold profN; rw [← hR]; exact Nat.le_ceil _
  have h2 : (profN d t : ℝ) < R * (1 + t) + 1 := by
    unfold profN; rw [← hR]; exact Nat.ceil_lt_add_one (by positivity)
  refine ⟨?_, ?_, ?_⟩
  · rw [abs_of_nonneg (by linarith)]
    exact (mul_le_mul_of_nonneg_right h5 (by linarith)).trans h1
  · nlinarith
  · nlinarith

lemma profN_bounds (hd : 3 ≤ d) : ∃ A : ℝ, ∀ᶠ t in atTop,
    (depthRate d * t ≤ profN d t ∧ (profN d t : ℝ) ≤ A * t) ∧ profRate d * (1 + |t|) ≤ profN d t ∧ t ≤ profN d t := by
  obtain ⟨A, -, hA⟩ := profN_spec (d := d) hd
  refine ⟨A, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
  obtain ⟨h1, h2, h3⟩ := hA t ht
  have h4 : max (profRate d) (depthRate d) * (1 + t) ≤ profN d t := Nat.le_ceil _
  have h5 := le_max_right (profRate d) (depthRate d)
  have h6 := depthRate_pos (d := d)
  exact ⟨⟨by nlinarith, by linarith⟩, h1, by linarith⟩

lemma sqrt_dB_div (hd : 3 ≤ d) : √(dB hd) / vel d = √(2 * diffCoef hd) := by
  have hv : 0 < vel d := by have := vel_ge_third hd; linarith
  rw [diffCoef, show 2 * (dB hd / (2 * vel d ^ 2)) = dB hd / vel d ^ 2 by field_simp,
    Real.sqrt_div (dB_nonneg hd), Real.sqrt_sq hv.le]

/-- The mean of a bounded continuous function of `𝔑/(v√t)` tends to that of a Gaussian. -/
theorem tendsto_pairAvg_depY (hd : 3 ≤ d) {f : ℝ → ℝ} (hf : Continuous f) {K : ℝ} (hK : ∀ x, |f x| ≤ K) :
    Tendsto (fun t => pairAvg (d := d) (L := 2 * profN d t) t (fun w w' => f (depY (profN d t) w w' / √t))) atTop
      (𝓝 (∫ x, f (√(2 * diffCoef hd) * x) ∂(gaussianReal 0 1))) := by
  obtain ⟨A, hA⟩ := profN_bounds (d := d) hd
  have hw := tendsto_depthLaw hd (profN d) (hA.mono fun t ht => ht.1)
  have hg : Continuous fun x : ℝ => f (x / vel d) := hf.comp (continuous_id.div_const _)
  have h := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hw
    (BoundedContinuousFunction.ofNormedAddCommGroup (fun x : ℝ => f (x / vel d)) hg K fun x => hK _)
  have e1 : ∀ t, ∫ x, f (x / vel d) ∂(depthLaw (d := d) (profN d t) t : Measure ℝ) =
      pairAvg (d := d) (L := 2 * profN d t) t (fun w w' => f (depY (profN d t) w w' / √t)) := fun t => by
    refine (integral_pairLaw t _ hg.measurable).trans ?_
    congr 1; funext w w'
    unfold depthDiff depY
    rw [div_right_comm]
  have e2 : ∫ x, f (x / vel d) ∂(depthGauss hd : Measure ℝ) =
      ∫ x, f (√(2 * diffCoef hd) * x) ∂(gaussianReal 0 1) := by
    show ∫ x, f (x / vel d) ∂(gaussianReal 0 (dB hd).toNNReal) = _
    rw [gaussianReal_toNNReal_eq_map (dB_nonneg hd), integral_map (by fun_prop) hg.aestronglyMeasurable]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only
    rw [← sqrt_dB_div hd, div_mul_eq_mul_div]
  rw [← e2]
  exact h.congr e1

/-- **Gaussian profile of the singlet-projector chains** (thm:singlet-gauss, first claim). For `d ≥ 3`, every
Noether charge and every test function `f`, as `|t| → ∞`,

  `Σ_x f(x/√|t|) c_t(x) → E f(√(2𝒟) G)`,  `G ~ N(0, 1)`. -/
theorem singlet_gauss (hd : 3 ≤ d) {J X : Matrix (Fin d) (Fin d) ℂ} (hX : IsCharge J X) {f f' f'' : ℝ → ℝ} {K : ℝ}
    (hf : IsTest f f' f'' K) :
    Tendsto (fun t => ∑' x : ℤ, f ((x : ℝ) / √|t|) * (sBond J).ct X t x) (cocompact ℝ)
      (𝓝 (∫ x, f (√(2 * diffCoef hd) * x) ∂(gaussianReal 0 1))) := by
  have key : Tendsto (fun t => ∑' x : ℤ, f ((x : ℝ) / √t) * (sBond J).ct X t x) atTop
      (𝓝 (∫ x, f (√(2 * diffCoef hd) * x) ∂(gaussianReal 0 1))) := by
    have hK : ∀ x, |f x| ≤ K := fun x => (hf.bound₀ x).trans
      (div_le_self hf.nonneg (one_le_pow₀ (by linarith [abs_nonneg x])))
    refine tendsto_of_tendsto_of_dist (tendsto_pairAvg_depY hd hf.continuous hK) ?_
    obtain ⟨C, hC, h⟩ := exists_profile_compare hd
    obtain ⟨A, hA⟩ := profN_bounds (d := d) hd
    have hz : Tendsto (fun t : ℝ => C * K / √(√t)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp Real.tendsto_sqrt_atTop)
    refine squeeze_zero' (Eventually.of_forall fun t => dist_nonneg) ?_ hz
    filter_upwards [hA, eventually_ge_atTop (1 : ℝ)] with t ht ht1
    rw [dist_comm, Real.dist_eq]
    exact h hX hf t ht.2.1 (Real.one_le_sqrt.2 ht1) (by rw [Real.sq_sqrt (by linarith)]; exact ht.2.2)
  refine (key.comp tendsto_norm_cocompact_atTop).congr fun t => ?_
  simp only [Function.comp_apply, Real.norm_eq_abs]
  rcases abs_choice t with h | h
  · rw [h]
  · rw [h]
    simp only [hX.ct_neg]

/-- **The variance of the transferred charge** (thm:singlet-gauss, second claim): `V(t)/(χ√|t|) → 2√(𝒟/π)` as
`|t| → ∞`. -/
theorem singlet_variance (hd : 3 ≤ d) {J X : Matrix (Fin d) (Fin d) ℂ} (hX : IsCharge J X) :
    Tendsto (fun t => (sBond J).Vt X t / (susceptibility X * √|t|)) (cocompact ℝ)
      (𝓝 (2 * √(diffCoef hd / Real.pi))) := by
  have hv : 0 < vel d := by have := vel_ge_third hd; linarith
  have hχ : 0 < susceptibility X := Kpz.CurrentBound.chi_pos hX.herm hX.ne_zero
  have hV : ∀ t, (sBond J).Vt X t / (susceptibility X * √|t|) = height (sBond J) X t 0 / √|t| := fun t => by
    rw [singlet_vt_eq hX.unitary hX.herm hX.ne_zero hX.skew, ← height_zero, mul_div_mul_left _ _ hχ.ne']
  simp only [hV]
  have hval : 2 * √(diffCoef hd / Real.pi) = dB hd ^ (1 / 2 : ℝ) * √(2 / Real.pi) / vel d := by
    rw [← Real.sqrt_eq_rpow, mul_div_right_comm, sqrt_dB_div hd, ← Real.sqrt_mul (by
      have := le_diffCoef hd
      have h3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
      have : 0 ≤ 2 / ((d : ℝ) ^ 2 - 1) := div_nonneg (by norm_num) (by nlinarith)
      linarith), show 2 * diffCoef hd * (2 / Real.pi) = 2 ^ 2 * (diffCoef hd / Real.pi) by ring,
      Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  have key : Tendsto (fun t => height (sBond J) X t 0 / √t) atTop (𝓝 (2 * √(diffCoef hd / Real.pi))) := by
    obtain ⟨C, hC, h⟩ := exists_height_error hd
    obtain ⟨A, hA⟩ := profN_bounds (d := d) hd
    have hm := (tendsto_depth_moment hd (profN d) (hA.mono fun t ht => ht.1) (s := 1) one_pos).div_const (vel d)
    simp only [Real.rpow_one, integral_abs_gaussianReal] at hm
    rw [hval]
    refine tendsto_of_tendsto_of_dist hm ?_
    have hz : Tendsto (fun t : ℝ => C / √t) atTop (𝓝 0) := tendsto_const_nhds.div_atTop Real.tendsto_sqrt_atTop
    refine squeeze_zero' (Eventually.of_forall fun t => dist_nonneg) ?_ hz
    filter_upwards [hA, eventually_ge_atTop (1 : ℝ)] with t ht ht1
    have hs0 : 0 < √t := Real.sqrt_pos.2 (by linarith)
    have hn1 : 1 ≤ profN d t := by
      have : (1 : ℝ) ≤ profN d t := ht1.trans ht.2.2
      exact_mod_cast this
    have h0 := (h hX t ht.2.1 0).1 (by simpa using hn1)
    simp only [Int.cast_zero, zero_sub, abs_neg, abs_zero, Real.sqrt_zero, add_zero, mul_one] at h0
    have e : pairAvg (d := d) (L := 2 * profN d t) t (fun w w' => |(dep w' (profN d t) : ℝ) - dep w (profN d t)|) /
        t ^ (1 / 2 : ℝ) / vel d =
        pairAvg (d := d) (L := 2 * profN d t) t (fun w w' => |depY (profN d t) w w'|) / √t := by
      have e1 : pairAvg (d := d) (L := 2 * profN d t) t (fun w w' => |depY (profN d t) w w'|) =
          (vel d)⁻¹ * pairAvg (d := d) (L := 2 * profN d t) t
            (fun w w' => |(dep w' (profN d t) : ℝ) - dep w (profN d t)|) := by
        rw [← pairAvg_mul_left]; congr 1; funext w w'
        unfold depY; rw [abs_div, abs_of_pos hv, div_eq_inv_mul]
      rw [e1, ← Real.sqrt_eq_rpow]; field_simp
    rw [e, dist_comm, Real.dist_eq, ← sub_div, abs_div, abs_of_pos hs0]
    exact div_le_div_of_nonneg_right h0 hs0.le
  refine (key.comp tendsto_norm_cocompact_atTop).congr fun t => ?_
  simp only [Function.comp_apply, Real.norm_eq_abs]
  rcases abs_choice t with h | h
  · rw [h]
  · rw [h]
    unfold height
    simp only [hX.ct_neg]

/-! ### Two classes of test functions -/

/-- Twice continuously differentiable functions with compact support are test functions. -/
theorem isTest_of_compact {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hs : HasCompactSupport f) :
    ∃ K, IsTest f (deriv f) (deriv (deriv f)) K := by
  have h1 : ContDiff ℝ 1 (deriv f) := by
    have : ContDiff ℝ (1 + 1) f := by simpa [one_add_one_eq_two] using hf
    exact (contDiff_succ_iff_deriv.1 this).2.2
  have h2 : Continuous (deriv (deriv f)) := h1.continuous_deriv le_rfl
  have hb : ∀ (g : ℝ → ℝ) (m : ℕ), Continuous g → HasCompactSupport g → ∃ K, ∀ x, |g x| * (1 + |x|) ^ m ≤ K := by
    intro g m hg hgs
    have hc : Continuous fun x : ℝ => g x * (1 + |x|) ^ m := by fun_prop
    obtain ⟨K, hK⟩ := (hgs.mul_right (f' := fun x : ℝ => (1 + |x|) ^ m)).exists_bound_of_continuous hc
    refine ⟨K, fun x => ?_⟩
    have h3 : |g x * (1 + |x|) ^ m| ≤ K := hK x
    rwa [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (1 + |x|) ^ m)] at h3
  obtain ⟨K₀, h₀⟩ := hb f 3 hf.continuous hs
  obtain ⟨K₁, h₁⟩ := hb (deriv f) 0 h1.continuous hs.deriv
  obtain ⟨K₂, h₂⟩ := hb (deriv (deriv f)) 4 h2 hs.deriv.deriv
  refine ⟨max (max K₀ K₁) K₂, ⟨fun x => (hf.differentiable (by norm_num) x).hasDerivAt,
    fun x => (h1.differentiable (by norm_num) x).hasDerivAt, fun x => ?_, fun x => ?_, fun x => ?_⟩⟩
  · rw [le_div_iff₀ (by positivity)]; exact (h₀ x).trans ((le_max_left _ _).trans (le_max_left _ _))
  · have := h₁ x; rw [pow_zero, mul_one] at this
    exact this.trans ((le_max_right _ _).trans (le_max_left _ _))
  · rw [le_div_iff₀ (by positivity)]; exact (h₂ x).trans (le_max_right _ _)

/-- Schwartz functions are test functions. -/
theorem isTest_of_schwartz (f : SchwartzMap ℝ ℝ) : ∃ K, IsTest f (deriv f) (deriv (deriv f)) K := by
  have hb : ∀ (g : SchwartzMap ℝ ℝ) (m : ℕ), ∃ K, ∀ x, |g x| * (1 + |x|) ^ m ≤ K := fun g m =>
    ⟨_, fun x => by
      have := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (m, 0)) (k := m) (n := 0) le_rfl le_rfl g x
      rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, Real.norm_eq_abs, mul_comm] at this
      exact this⟩
  obtain ⟨g, hg⟩ : ∃ g : SchwartzMap ℝ ℝ, g = SchwartzMap.derivCLM ℝ ℝ f := ⟨_, rfl⟩
  have eg : (g : ℝ → ℝ) = deriv f := by rw [hg]; funext x; exact SchwartzMap.derivCLM_apply ℝ f x
  obtain ⟨k, hk⟩ : ∃ k : SchwartzMap ℝ ℝ, k = SchwartzMap.derivCLM ℝ ℝ g := ⟨_, rfl⟩
  have ek : (k : ℝ → ℝ) = deriv (deriv f) := by
    rw [hk, ← eg]; funext x; exact SchwartzMap.derivCLM_apply ℝ g x
  obtain ⟨K₀, h₀⟩ := hb f 3
  obtain ⟨K₁, h₁⟩ := hb g 0
  obtain ⟨K₂, h₂⟩ := hb k 4
  rw [← ek, ← eg]
  refine ⟨max (max K₀ K₁) K₂, ⟨fun x => ?_, fun x => ?_, fun x => ?_, fun x => ?_, fun x => ?_⟩⟩
  · rw [eg]; exact f.hasDerivAt x
  · rw [ek, ← eg]; exact g.hasDerivAt x
  · rw [le_div_iff₀ (by positivity)]; exact (h₀ x).trans ((le_max_left _ _).trans (le_max_left _ _))
  · have := h₁ x; rw [pow_zero, mul_one] at this
    exact this.trans ((le_max_right _ _).trans (le_max_left _ _))
  · rw [le_div_iff₀ (by positivity)]; exact (h₂ x).trans (le_max_right _ _)

end Kpz.Singlet
