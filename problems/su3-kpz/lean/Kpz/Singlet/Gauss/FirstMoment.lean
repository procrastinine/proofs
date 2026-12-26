import Kpz.Singlet.Gauss.CurrentDensity
import Kpz.Transport.LogMoment
import Kpz.Profile.WaveStepMass

/-!
# The first absolute frequency moment

For the singlet-projector chains with `d ≥ 3` and every Noether charge, the first absolute moment of the frequency
measure of a charge wave has a logarithm (thm:singlet-spectral (iv), `singlet_first_moment`):

  `m₁(k) / (D_k² log(1/D_k)) → 4𝒟/π`  as `k → 0`.

`exists_wave_moment_compare` compares `1 - C(k, t)` with `D_k² X₂(t)/2`: the difference is at most a constant times
`D_k² k² t²` for `t ≥ 1`. So `1 - C(k, t) ≈ D_k² 𝒟 t` for `1 ≪ t ≪ 1/D_k²`, and `tendsto_log_moment` applies to
`m₁(k) = (2/π) ∫_0^∞ (1 - C(k, t))/t² dt`.
-/

noncomputable section

open Filter Topology MeasureTheory ProbabilityTheory Kpz.Setting Kpz.Rows Kpz.TraceState Matrix Set
open Kpz.ZeroMomentum Kpz.Transport
open scoped InnerProductSpace ComplexConjugate ENNReal

namespace Kpz.Singlet

variable {d : ℕ} [NeZero d]

/-- `|cos x - 1 + x²/2| ≤ (5/2) x⁴`. -/
lemma abs_cos_sub_quad_le (x : ℝ) : |Real.cos x - (1 - x ^ 2 / 2)| ≤ 5 / 2 * x ^ 4 := by
  rcases le_total |x| 1 with h | h
  · refine (Real.cos_bound h).trans ?_
    have e : |x| ^ 4 = x ^ 4 := by rw [← abs_pow, abs_of_nonneg (by positivity)]
    rw [e]; nlinarith [show 0 ≤ x ^ 4 by positivity]
  · have h1 : 1 ≤ x ^ 2 := by rw [← sq_abs]; nlinarith
    have h2 : x ^ 2 ≤ x ^ 4 := by nlinarith
    have h3 := Real.neg_one_le_cos x
    have h4 := Real.cos_le_one x
    rw [abs_le]; constructor <;> nlinarith

/-- The remainder `D_k² r²/2 - (1 - cos kr)`. -/
def waveRem (k : ℝ) (r : ℤ) : ℝ := Dk k ^ 2 / 2 * (r : ℝ) ^ 2 - (1 - Real.cos (k * r))

lemma second_waveRem (k : ℝ) (r : ℤ) : second (waveRem k) r = Dk k ^ 2 * (1 - Real.cos (k * r)) := by
  have h := second_cos k r
  unfold second at h ⊢
  unfold waveRem
  push_cast at h ⊢
  linear_combination h

lemma abs_second_waveRem_le (k : ℝ) (r : ℤ) :
    |second (waveRem k) r| ≤ Dk k ^ 2 * k ^ 2 / 2 * (1 + |(r : ℝ)|) ^ (2 : ℝ) := by
  have h1 : 0 ≤ 1 - Real.cos (k * r) := by linarith [Real.cos_le_one (k * r)]
  have h2 : 1 - Real.cos (k * r) ≤ (k * r) ^ 2 / 2 := by linarith [Real.one_sub_sq_div_two_le_cos (x := k * r)]
  rw [second_waveRem, abs_of_nonneg (mul_nonneg (sq_nonneg _) h1), Real.rpow_two]
  have h3 : (r : ℝ) ^ 2 ≤ (1 + |(r : ℝ)|) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (by linarith [abs_nonneg (r : ℝ)]) 2
  calc Dk k ^ 2 * (1 - Real.cos (k * r)) ≤ Dk k ^ 2 * ((k * r) ^ 2 / 2) :=
        mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
    _ = Dk k ^ 2 * k ^ 2 / 2 * (r : ℝ) ^ 2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h3 (by positivity)

lemma abs_waveRem_le_growth (k : ℝ) (r : ℤ) : |waveRem k r| ≤ (Dk k ^ 2 / 2 + 2) * (1 + |(r : ℝ)|) ^ 2 := by
  have h1 := Real.cos_le_one (k * r)
  have h2 := Real.neg_one_le_cos (k * r)
  have h3 : (r : ℝ) ^ 2 ≤ (1 + |(r : ℝ)|) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (by linarith [abs_nonneg (r : ℝ)]) 2
  have h4 : 1 ≤ (1 + |(r : ℝ)|) ^ 2 := one_le_pow₀ (by linarith [abs_nonneg (r : ℝ)])
  have h5 : 0 ≤ Dk k ^ 2 / 2 := by positivity
  have h6 := mul_le_mul_of_nonneg_left h3 h5
  have h7 : 0 ≤ Dk k ^ 2 / 2 * (r : ℝ) ^ 2 := by positivity
  unfold waveRem
  rw [abs_le]; constructor <;> nlinarith

/-- `|D_k² r²/2 - (1 - cos kr)| ≤ 5 k⁴ r⁴` for integers `r`. -/
lemma abs_waveRem_le (k : ℝ) (r : ℤ) : |waveRem k r| ≤ 5 * k ^ 4 * (r : ℝ) ^ 4 := by
  rcases eq_or_ne r 0 with rfl | hr
  · unfold waveRem; simp
  have hr1 : (1 : ℝ) ≤ (r : ℝ) ^ 2 := by
    have : (1 : ℤ) ≤ r ^ 2 := by have := sq_pos_of_ne_zero hr; omega
    exact_mod_cast this
  have h1 := abs_cos_sub_quad_le (k * r)
  have h2 := abs_cos_sub_quad_le k
  have h3 := Kpz.Dk_sq k
  have h4 : |Dk k ^ 2 - k ^ 2| ≤ 5 * k ^ 4 := by
    rw [h3, show 2 - 2 * Real.cos k - k ^ 2 = -2 * (Real.cos k - (1 - k ^ 2 / 2)) by ring, abs_mul]
    norm_num
    linarith
  have h5 : (r : ℝ) ^ 2 ≤ (r : ℝ) ^ 4 := by nlinarith
  have e : waveRem k r = (Dk k ^ 2 - k ^ 2) * ((r : ℝ) ^ 2 / 2) + (Real.cos (k * r) - (1 - (k * r) ^ 2 / 2)) := by
    unfold waveRem; ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (r : ℝ) ^ 2 / 2)]
  have h6 := mul_le_mul_of_nonneg_right h4 (by positivity : 0 ≤ (r : ℝ) ^ 2 / 2)
  have h7 : 5 * k ^ 4 * ((r : ℝ) ^ 2 / 2) ≤ 5 * k ^ 4 * ((r : ℝ) ^ 4 / 2) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h8 : 5 / 2 * (k * r) ^ 4 = 5 * k ^ 4 * ((r : ℝ) ^ 4 / 2) := by ring
  linarith

lemma abs_interp_waveRem_le (k y : ℝ) : |interp (waveRem k) y| ≤ 40 * k ^ 4 * (1 + |y| ^ (4 : ℝ)) := by
  have h0 := Int.fract_nonneg y
  have h1 := (Int.fract_lt_one y).le
  have hY := Int.floor_add_fract y
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = Int.fract y := ⟨_, rfl⟩
  rw [← hθ] at h0 h1 hY
  have hb : ∀ r : ℤ, |(r : ℝ)| ≤ 1 + |y| → |waveRem k r| ≤ 40 * k ^ 4 * (1 + |y| ^ (4 : ℝ)) := fun r hr => by
    refine (abs_waveRem_le k r).trans ?_
    have h2 : (r : ℝ) ^ 4 ≤ (1 + |y|) ^ 4 := by
      rw [← abs_of_nonneg (by positivity : 0 ≤ (r : ℝ) ^ 4), abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) hr 4
    have h3 : (1 + |y|) ^ 4 ≤ 8 * (1 + |y| ^ 4) := by
      obtain ⟨u, hu⟩ : ∃ u, u = |y| := ⟨_, rfl⟩
      rw [← hu]
      nlinarith [sq_nonneg (u - 1), sq_nonneg (u ^ 2 - 1), sq_nonneg (u ^ 2 - u), sq_nonneg (u ^ 2 - 2 * u + 1)]
    have h4 : |y| ^ (4 : ℝ) = |y| ^ 4 := by
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [h4]
    calc 5 * k ^ 4 * (r : ℝ) ^ 4 ≤ 5 * k ^ 4 * (8 * (1 + |y| ^ 4)) :=
          mul_le_mul_of_nonneg_left (h2.trans h3) (by positivity)
      _ = _ := by ring
  have b1 := hb ⌊y⌋ (by
    rw [abs_le]; have := neg_abs_le y; have := le_abs_self y; constructor <;> linarith)
  have b2 := hb (⌊y⌋ + 1) (by
    push_cast; rw [abs_le]; have := neg_abs_le y; have := le_abs_self y; constructor <;> linarith)
  unfold interp
  rw [← hθ]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg h0, abs_of_nonneg (by linarith : 0 ≤ 1 - θ)]
  nlinarith [mul_le_mul_of_nonneg_left b1 (by linarith : 0 ≤ 1 - θ), mul_le_mul_of_nonneg_left b2 h0]

/-- **A charge wave and the second moment**: `|1 - C(k, t) - D_k² X₂(t)/2| ≤ C D_k⁴ t²` for `|k| ≤ π`, `t ≥ 1`. -/
theorem exists_wave_moment_compare (hd : 3 ≤ d) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {J X : Matrix (Fin d) (Fin d) ℂ}, IsCharge J X → ∀ k t : ℝ, |k| ≤ Real.pi → 1 ≤ t →
      |(1 - ∑' x : ℤ, Real.cos (k * x) * (sBond J).ct X t x) -
        Dk k ^ 2 / 2 * ∑' x : ℤ, (x : ℝ) ^ 2 * (sBond J).ct X t x| ≤ C * (Dk k ^ 4 * t ^ 2) := by
  have hd0 : 0 < d := by omega
  have hv : 0 < vel d := by have := vel_ge_third hd; linarith
  obtain ⟨C, hC, h⟩ := exists_sum_compare (d := d) hd 2
  obtain ⟨C₁, hC₁, h₁⟩ := pairAvg_depDiff_rpow_le (d := d) (by omega) (s := 4) (by norm_num)
  obtain ⟨A, hA1, hA⟩ := profN_spec (d := d) hd
  obtain ⟨B, hB⟩ : ∃ B, B = 40 * (1 + (vel d)⁻¹ ^ (4 : ℝ) * (C₁ * A ^ 2)) := ⟨_, rfl⟩
  have hB0 : 0 ≤ B := by rw [hB]; positivity
  refine ⟨C * 4 + B * 16, by positivity, ?_⟩
  intro J X hX k t hk ht1
  have ht0 : 0 < t := by linarith
  -- `|k| ≤ 2 D_k`
  have hkD : k ^ 2 ≤ 4 * Dk k ^ 2 := by
    have h1 : |k| ≤ 2 * Dk k := by
      have h2 := Dk_ge_abs_jordan hk
      have h3 : (1 : ℝ) / 2 ≤ 2 / Real.pi := by
        rw [div_le_div_iff₀ two_pos Real.pi_pos]; linarith [Real.pi_le_four]
      nlinarith [mul_le_mul_of_nonneg_right h3 (abs_nonneg k)]
    rw [← sq_abs k]
    have := Kpz.Dk_nonneg k
    nlinarith [abs_nonneg k]
  have hkD4 : k ^ 4 ≤ 16 * Dk k ^ 4 := by nlinarith [sq_nonneg k, sq_nonneg (Dk k)]
  obtain ⟨n1, n2, n3⟩ := hA t ht1
  obtain ⟨n, hn⟩ : ∃ n, n = profN d t := ⟨_, rfl⟩
  -- summability and the splitting of the sum
  have s0 : Summable fun r : ℤ => (sBond J).ct X t r := by
    have := (h hX (φ := fun _ => 1) (K := 0) (K' := 1) (N := 0) (fun r => by unfold second; norm_num)
      (fun r => by simp) t ht1).1
    simpa using this
  have s1 := (h hX (φ := fun r : ℤ => Real.cos (k * r)) (K := Dk k ^ 2) (K' := 1) (N := 0)
    (fun r => by
      rw [second_cos, abs_neg, abs_mul, abs_of_nonneg (sq_nonneg _)]
      refine mul_le_mul_of_nonneg_left ((Real.abs_cos_le_one _).trans ?_) (sq_nonneg _)
      exact Real.one_le_rpow (by linarith [abs_nonneg (r : ℝ)]) (by norm_num))
    (fun r => by rw [pow_zero, mul_one]; exact Real.abs_cos_le_one _) t ht1).1
  have s2 := (h hX (φ := fun r : ℤ => (r : ℝ) ^ 2) (K := 2) (K' := 1) (N := 2)
    (fun r => by
      have e : second (fun r : ℤ => (r : ℝ) ^ 2) r = 2 := by unfold second; push_cast; ring
      rw [e, abs_of_pos two_pos]
      have := Real.one_le_rpow (x := 1 + |(r : ℝ)|) (z := 2) (by linarith [abs_nonneg (r : ℝ)]) (by norm_num)
      linarith)
    (fun r => by
      rw [abs_of_nonneg (sq_nonneg _), one_mul, ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (by linarith [abs_nonneg (r : ℝ)]) 2) t ht1).1
  have hsum := (sBond J).ct_sum hX.conserves hX.herm hX.ne_zero hX.traceless t
  have e1 : ∑' r : ℤ, waveRem k r * (sBond J).ct X t r =
      Dk k ^ 2 / 2 * ∑' x : ℤ, (x : ℝ) ^ 2 * (sBond J).ct X t x -
        (1 - ∑' x : ℤ, Real.cos (k * x) * (sBond J).ct X t x) := by
    have e2 : ∀ r : ℤ, waveRem k r * (sBond J).ct X t r = Dk k ^ 2 / 2 * ((r : ℝ) ^ 2 * (sBond J).ct X t r) -
        ((sBond J).ct X t r - Real.cos (k * r) * (sBond J).ct X t r) := fun r => by unfold waveRem; ring
    rw [tsum_congr e2, (s2.mul_left _).tsum_sub (s0.sub s1), tsum_mul_left, s0.tsum_sub s1, hsum]
  have h1 := (h hX (abs_second_waveRem_le k) (abs_waveRem_le_growth k) t ht1).2
  rw [e1, ← hn] at h1
  -- the two errors
  have h2 : C * (Dk k ^ 2 * k ^ 2 / 2) * √t ^ max ((2 : ℝ) + 15 / 8) 0 ≤ C * 4 * (Dk k ^ 4 * t ^ 2) := by
    have e3 : √t ^ max ((2 : ℝ) + 15 / 8) 0 ≤ t ^ 2 := by
      rw [max_eq_left (by norm_num), Real.sqrt_eq_rpow, ← Real.rpow_mul ht0.le, ← Real.rpow_two]
      exact Real.rpow_le_rpow_of_exponent_le ht1 (by norm_num)
    have e4 : Dk k ^ 2 * k ^ 2 / 2 ≤ 4 * Dk k ^ 4 := by nlinarith [sq_nonneg (Dk k)]
    calc C * (Dk k ^ 2 * k ^ 2 / 2) * √t ^ max ((2 : ℝ) + 15 / 8) 0 ≤ C * (4 * Dk k ^ 4) * t ^ 2 := by gcongr
      _ = _ := by ring
  have h3 : |pairAvg (d := d) (L := 2 * n) t (fun w w' => interp (waveRem k) (depY n w w'))| ≤
      B * 16 * (Dk k ^ 4 * t ^ 2) := by
    have e0 := abs_pairAvg_sub_le (d := d) (L := 2 * n) t (fun w w' => interp (waveRem k) (depY n w w')) fun _ _ => 0
    simp only [pairAvg_const hd0, sub_zero] at e0
    refine e0.trans ((pairAvg_mono t fun w w' => abs_interp_waveRem_le k (depY n w w')).trans ?_)
    rw [pairAvg_mul_left, pairAvg_add, pairAvg_const hd0]
    have e5 : (fun w w' : Config d (2 * n) => |depY n w w'| ^ (4 : ℝ)) =
        fun w w' => (vel d)⁻¹ ^ (4 : ℝ) * |(dep w' n : ℝ) - dep w n| ^ (4 : ℝ) := by
      funext w w'
      unfold depY
      rw [abs_div, abs_of_pos hv, div_eq_inv_mul, Real.mul_rpow (by positivity) (abs_nonneg _)]
    rw [e5, pairAvg_mul_left]
    have e6 := h₁ (2 * n) t n (by omega)
    have e7 : ((n : ℝ) + 1) ^ ((4 : ℝ) / 2) ≤ A ^ 2 * t ^ 2 := by
      rw [show (4 : ℝ) / 2 = 2 by norm_num, Real.rpow_two, ← mul_pow]
      exact pow_le_pow_left₀ (by positivity) (by rw [hn]; exact n3) 2
    have e8 : 1 ≤ t ^ 2 := one_le_pow₀ ht1
    have e9 : pairAvg (d := d) (L := 2 * n) t (fun w w' => |(dep w' n : ℝ) - dep w n| ^ (4 : ℝ)) ≤
        C₁ * (A ^ 2 * t ^ 2) := e6.trans (mul_le_mul_of_nonneg_left e7 hC₁)
    have e10 : 0 ≤ (vel d)⁻¹ ^ (4 : ℝ) := by positivity
    have e11 : 1 + (vel d)⁻¹ ^ (4 : ℝ) * pairAvg (d := d) (L := 2 * n) t
        (fun w w' => |(dep w' n : ℝ) - dep w n| ^ (4 : ℝ)) ≤ (1 + (vel d)⁻¹ ^ (4 : ℝ) * (C₁ * A ^ 2)) * t ^ 2 := by
      have := mul_le_mul_of_nonneg_left e9 e10
      nlinarith
    calc 40 * k ^ 4 * _ ≤ 40 * (16 * Dk k ^ 4) * ((1 + (vel d)⁻¹ ^ (4 : ℝ) * (C₁ * A ^ 2)) * t ^ 2) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left hkD4 (by norm_num)) e11 ?_ (by positivity)
          have e12 : 0 ≤ pairAvg (d := d) (L := 2 * n) t
              (fun w w' => |(dep w' n : ℝ) - dep w n| ^ (4 : ℝ)) := by
            rw [← pairAvg_const (d := d) (L := 2 * n) hd0 t 0]
            exact pairAvg_mono t fun w w' => Real.rpow_nonneg (abs_nonneg _) _
          exact add_nonneg zero_le_one (mul_nonneg e10 e12)
      _ = _ := by rw [hB]; ring
  rw [abs_le] at h1 h3 ⊢
  constructor <;> linarith

/-- **The first absolute frequency moment** (thm:singlet-spectral (iv)): `m₁(k)/(D_k² log(1/D_k)) → 4𝒟/π`. -/
theorem singlet_first_moment (hd : 3 ≤ d) {J X : Matrix (Fin d) (Fin d) ℂ} (hX : IsCharge J X) :
    Tendsto (fun k => (∫ ω, |ω| ∂((sBond J).Sk X k)) / (Dk k ^ 2 * Real.log (1 / Dk k))) (𝓝[≠] 0)
      (𝓝 (4 * diffCoef hd / Real.pi)) := by
  have hι := singlet_iota_pos hd hX
  have hdata := (sBond J).chainData hX.conserves hX.herm hX.ne_zero hX.traceless
  obtain ⟨Δ, hΔ⟩ : ∃ Δ : ℝ → ℝ → ℝ, Δ = fun k t => ∫ ω, (1 - Real.cos (ω * t)) ∂((sBond J).Sk X k) := ⟨_, rfl⟩
  have hP : ∀ k, IsProbabilityMeasure ((sBond J).Sk X k) := fun k =>
    (sBond J).Sk_prob hX.herm hX.ne_zero hX.traceless k
  have hC : ∀ k t, 1 - ∑' x : ℤ, Real.cos (k * x) * (sBond J).ct X t x = Δ k t := fun k t => by
    rw [hΔ]; exact hdata.one_sub_cos_sum_eq k t
  have hcosi : ∀ k t, Integrable (fun ω : ℝ => 1 - Real.cos (ω * t)) ((sBond J).Sk X k) := fun k t => by
    have := hP k
    refine (integrable_const (2 : ℝ)).mono' (by fun_prop) (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith [Real.cos_le_one (ω * t), Real.neg_one_le_cos (ω * t)]
  have h0 : ∀ k t, 0 ≤ Δ k t := fun k t => by
    rw [hΔ]; exact integral_nonneg fun ω => by simp only [Pi.zero_apply]; linarith [Real.cos_le_one (ω * t)]
  have h2 : ∀ k t, Δ k t ≤ 2 := fun k t => by
    have := hP k
    rw [hΔ]
    refine (integral_mono (hcosi k t) (integrable_const 2) fun ω => ?_).trans (by simp)
    simp only; linarith [Real.neg_one_le_cos (ω * t)]
  have h1 : ∀ k t, Δ k t ≤ Dk k ^ 2 * ((sBond J).iota X / 2 * t ^ 2) := fun k t => by
    rw [← hC, hdata.one_sub_eq_kern]
    have h3 : ∫ ω, kernT t ω ∂((sBond J).Ik X k) ≤ t ^ 2 * (sBond J).iota X := by
      refine (integral_mono (integrable_kernT t) (integrable_const (t ^ 2)) fun ω => kernT_le t ω).trans ?_
      rw [integral_const, smul_eq_mul, measureReal_def,
        Bond.Ik_univ _ hX.conserves hX.herm hX.ne_zero k, ENNReal.toReal_ofReal hι.le, mul_comm]
    calc Dk k ^ 2 / 2 * ∫ ω, kernT t ω ∂((sBond J).Ik X k) ≤ Dk k ^ 2 / 2 * (t ^ 2 * (sBond J).iota X) :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = _ := by ring
  -- the first moment as a time integral
  have hsq : ∀ k, Integrable (fun ω : ℝ => |ω| ^ (1 : ℝ)) ((sBond J).Sk X k) := fun k => by
    have := hP k
    simp only [Real.rpow_one]
    exact Kpz.Fibre.integrable_abs_of_lintegral ((sBond J).Sk_ward' hX.conserves hX.herm hX.ne_zero hX.traceless k).1
  have hw : ∀ t ∈ Ioi (0 : ℝ), weight 1 t = (t ^ 2)⁻¹ := fun t ht => by
    unfold weight
    rw [abs_of_pos ht, show (-1 - 1 : ℝ) = -2 by norm_num, Real.rpow_neg (le_of_lt ht), Real.rpow_two]
  have hm : ∀ k, IntegrableOn (fun t => Δ k t * (t ^ 2)⁻¹) (Ioi 0) ∧
      ∫ t in Ioi 0, Δ k t * (t ^ 2)⁻¹ = Real.pi / 2 * ∫ ω, |ω| ∂((sBond J).Sk X k) := fun k => by
    have := hP k
    obtain ⟨h3, h4⟩ := absolute_moment_formula ((sBond J).Sk X k) one_pos (by norm_num) (hsq k)
    have e : EqOn (fun t => (∫ ω, (1 - Real.cos (ω * t)) ∂((sBond J).Sk X k)) * weight 1 t)
        (fun t => Δ k t * (t ^ 2)⁻¹) (Ioi 0) := fun t ht => by
      simp only; rw [hw t ht, hΔ]
    refine ⟨h3.congr_fun e measurableSet_Ioi, ?_⟩
    rw [← setIntegral_congr_fun measurableSet_Ioi e, h4, Kpz.Profile.Step.momentNormalizer_one]
    unfold freqMoment
    simp only [Real.rpow_one]
  -- the linear range
  have hmom := (singlet_second_moment hd hX).mono_left atTop_le_cocompact
  obtain ⟨C, hC0, hcmp⟩ := exists_wave_moment_compare (d := d) hd
  have key := tendsto_log_moment (Δ := Δ) (D := Dk) (𝒟 := diffCoef hd) (A := (sBond J).iota X / 2)
    Kpz.Transport.Scalar.Dk_tendsto_pos (diffCoef_pos hd).le (by positivity) (fun k => (hm k).1) h0 h2 h1
    fun ε hε => by
      obtain ⟨T, hT⟩ := eventually_atTop.1 ((Metric.tendsto_nhds.1 hmom (2 * ε) (by positivity)).and
        (eventually_ge_atTop (1 : ℝ)))
      refine ⟨max T 1, C, le_max_right _ _, hC0, ?_⟩
      have hk : ∀ᶠ k : ℝ in 𝓝[≠] 0, |k| ≤ Real.pi := by
        have : ∀ᶠ k : ℝ in 𝓝 0, |k| ≤ Real.pi := by
          filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) Real.pi_pos] with k hk
          simpa using hk
        exact this.filter_mono nhdsWithin_le_nhds
      filter_upwards [hk] with k hk t ht
      have ht1 : 1 ≤ t := (le_max_right _ _).trans ht
      have ht0 : 0 < t := by linarith
      have h3 := (hT t ((le_max_left _ _).trans ht)).1
      rw [Real.dist_eq, abs_of_pos ht0] at h3
      obtain ⟨M, hM⟩ : ∃ M, M = ∑' x : ℤ, (x : ℝ) ^ 2 * (sBond J).ct X t x := ⟨_, rfl⟩
      have h4 := hcmp hX k t hk ht1
      rw [hC, ← hM] at h4
      rw [← hM] at h3
      have h5 : |M - 2 * diffCoef hd * t| ≤ 2 * ε * t := by
        have e : M - 2 * diffCoef hd * t = (M / t - 2 * diffCoef hd) * t := by field_simp
        rw [e, abs_mul, abs_of_pos ht0]
        exact mul_le_mul_of_nonneg_right h3.le ht0.le
      have h6 : |Dk k ^ 2 / 2 * M - Dk k ^ 2 * (diffCoef hd * t)| ≤ Dk k ^ 2 * (ε * t) := by
        rw [show Dk k ^ 2 / 2 * M - Dk k ^ 2 * (diffCoef hd * t) =
          Dk k ^ 2 / 2 * (M - 2 * diffCoef hd * t) by ring, abs_mul, abs_of_nonneg (by positivity)]
        refine (mul_le_mul_of_nonneg_left h5 (by positivity)).trans (le_of_eq (by ring))
      have h7 : C * (Dk k ^ 4 * t ^ 2) = Dk k ^ 2 * (C * (Dk k ^ 2 * t ^ 2)) := by ring
      rw [h7] at h4
      rw [mul_add]
      rw [abs_le] at h4 h6 ⊢
      constructor <;> linarith
  have := key.const_mul (2 / Real.pi)
  rw [show 2 / Real.pi * (2 * diffCoef hd) = 4 * diffCoef hd / Real.pi by ring] at this
  refine this.congr fun k => ?_
  rw [(hm k).2]
  have := Real.pi_ne_zero
  field_simp

end Kpz.Singlet
