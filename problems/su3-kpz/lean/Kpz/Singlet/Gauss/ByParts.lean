import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.PSeries
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Summation by parts on the integers

* `second φ r = φ(r+1) - 2 φ(r) + φ(r-1)`, and `tsum_second_mul`: `Σ_r φ(r) (D²h)(r) = Σ_r h(r) (D²φ)(r)` for `h`
  of linear growth and `φ` with cubic decay.
* `tsum_abs_sub_mul_second`: for real `Y` with integer part `m` and fractional part `ϑ`,
  `½ Σ_r |r - Y| (D²φ)(r) = (1 - ϑ) φ(m) + ϑ φ(m+1)`.
* `abs_second_scale_le`: the second difference of `r ↦ f(r/Λ)` in terms of the second derivative of `f`.
* `tsum_inv_sq_le`: `Σ_r (1 + |r|/Λ)⁻² ≤ 3Λ` for `Λ ≥ 1`.
-/

noncomputable section

open Filter Topology

namespace Kpz.Singlet

/-- The second difference of a function on the integers. -/
def second (φ : ℤ → ℝ) (r : ℤ) : ℝ := φ (r + 1) - 2 * φ r + φ (r - 1)

/-- A function on the integers of at most linear growth. -/
def LinGrowth (h : ℤ → ℝ) : Prop := ∃ K : ℝ, ∀ r, |h r| ≤ K * (1 + |(r : ℝ)|)

/-- A function on the integers with cubic decay. -/
def CubeDecay (φ : ℤ → ℝ) : Prop := ∃ K : ℝ, ∀ r, |φ r| ≤ K / (1 + |(r : ℝ)|) ^ 3

lemma summable_inv_one_add_sq : Summable fun r : ℤ => 1 / (1 + |(r : ℝ)|) ^ 2 := by
  have h : Summable fun n : ℕ => 1 / (1 + (n : ℝ)) ^ 2 := by
    have := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 (by norm_num : 1 < 2))
    refine this.congr fun n => ?_
    push_cast; ring
  refine Summable.of_nat_of_neg_add_one ?_ ?_
  · refine h.congr fun n => ?_
    rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg n)]
  · have h2 := (summable_nat_add_iff 1).2 h
    refine h2.congr fun n => ?_
    have : |((-((n : ℤ) + 1) : ℤ) : ℝ)| = n + 1 := by
      push_cast; rw [abs_neg, abs_of_nonneg (by positivity)]
    rw [this]; push_cast; ring

lemma LinGrowth.nonneg_bound {h : ℤ → ℝ} (hh : LinGrowth h) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ r, |h r| ≤ K * (1 + |(r : ℝ)|) := by
  obtain ⟨K, hK⟩ := hh
  refine ⟨|K|, abs_nonneg K, fun r => (hK r).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (le_abs_self K) (by positivity)

lemma LinGrowth.shift {h : ℤ → ℝ} (hh : LinGrowth h) (s : ℤ) : LinGrowth fun r => h (r + s) := by
  obtain ⟨K, hK0, hK⟩ := hh.nonneg_bound
  refine ⟨K * (1 + |(s : ℝ)|), fun r => (hK _).trans ?_⟩
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hK0
  push_cast
  have h1 := abs_add_le (r : ℝ) s
  nlinarith [abs_nonneg (r : ℝ), abs_nonneg (s : ℝ), mul_nonneg (abs_nonneg (r : ℝ)) (abs_nonneg (s : ℝ))]

lemma summable_mul_of_decay {h φ : ℤ → ℝ} (hh : LinGrowth h) (hφ : CubeDecay φ) :
    Summable fun r => φ r * h r := by
  obtain ⟨K, hK0, hK⟩ := hh.nonneg_bound
  obtain ⟨M, hM⟩ := hφ
  refine (summable_inv_one_add_sq.mul_left (K * M)).of_norm_bounded fun r => ?_
  rw [Real.norm_eq_abs, abs_mul]
  have h0 : 0 < 1 + |(r : ℝ)| := by positivity
  calc |φ r| * |h r| ≤ M / (1 + |(r : ℝ)|) ^ 3 * (K * (1 + |(r : ℝ)|)) :=
        mul_le_mul (hM r) (hK r) (abs_nonneg _) ((abs_nonneg _).trans (hM r))
    _ = K * M * (1 / (1 + |(r : ℝ)|) ^ 2) := by field_simp

/-- Summation by parts, twice, for summable products. -/
theorem tsum_second_mul_of_summable {h φ : ℤ → ℝ} (hs : ∀ s : ℤ, Summable fun r => φ r * h (r + s)) :
    (Summable fun r => h r * second φ r) ∧ (Summable fun r => φ r * second h r) ∧
      ∑' r, h r * second φ r = ∑' r, φ r * second h r := by
  have hshift : ∀ s : ℤ, (Summable fun r => φ (r - s) * h r) ∧ ∑' r, φ (r - s) * h r = ∑' r, φ r * h (r + s) :=
    fun s => by
    have e : ∀ r, φ (r - s) * h r = (fun r => φ r * h (r + s)) (Equiv.subRight s r) := fun r => by
      simp only [Equiv.subRight_apply, sub_add_cancel]
    refine ⟨((Equiv.subRight s).summable_iff.2 (hs s)).congr fun r => (e r).symm, ?_⟩
    rw [← (Equiv.subRight s).tsum_eq fun r => φ r * h (r + s)]
    exact tsum_congr e
  obtain ⟨s1, e1⟩ := hshift (-1)
  obtain ⟨s2, e2⟩ := hshift 1
  have s0 : Summable fun r => φ r * h r := (hs 0).congr fun r => by rw [add_zero]
  have t1 := hs (-1)
  have t2 := hs 1
  have eL : ∀ r, h r * second φ r = φ (r - (-1)) * h r - 2 * (φ r * h r) + φ (r - 1) * h r := fun r => by
    rw [second, sub_neg_eq_add]; ring
  have eR : ∀ r, φ r * second h r = φ r * h (r + -1) - 2 * (φ r * h r) + φ r * h (r + 1) := fun r => by
    rw [second, ← sub_eq_add_neg]; ring
  refine ⟨((s1.sub (s0.mul_left 2)).add s2).congr fun r => (eL r).symm,
    ((t1.sub (s0.mul_left 2)).add t2).congr fun r => (eR r).symm, ?_⟩
  rw [tsum_congr eL, tsum_congr eR, (s1.sub (s0.mul_left 2)).tsum_add s2, s1.tsum_sub (s0.mul_left 2),
    (t1.sub (s0.mul_left 2)).tsum_add t2, t1.tsum_sub (s0.mul_left 2), e1, e2]

/-- **Summation by parts**, twice. -/
theorem tsum_second_mul {h φ : ℤ → ℝ} (hh : LinGrowth h) (hφ : CubeDecay φ) :
    (Summable fun r => h r * second φ r) ∧ ∑' r, h r * second φ r = ∑' r, φ r * second h r := by
  obtain ⟨h1, -, h2⟩ := tsum_second_mul_of_summable fun s => summable_mul_of_decay (hh.shift s) hφ
  exact ⟨h1, h2⟩

lemma linGrowth_abs_sub (Y : ℝ) : LinGrowth fun r => |(r : ℝ) - Y| :=
  ⟨1 + |Y|, fun r => by
    rw [abs_abs]
    have := abs_sub (r : ℝ) Y
    nlinarith [abs_nonneg (r : ℝ), abs_nonneg Y, mul_nonneg (abs_nonneg (r : ℝ)) (abs_nonneg Y)]⟩

/-- The second difference of `|r - Y|` is carried by the two integers next to `Y`. -/
lemma second_abs_sub (Y : ℝ) (r : ℤ) : second (fun r => |(r : ℝ) - Y|) r =
    (if r = ⌊Y⌋ then 2 * (1 - Int.fract Y) else 0) + (if r = ⌊Y⌋ + 1 then 2 * Int.fract Y else 0) := by
  obtain ⟨m, hm⟩ : ∃ m, m = ⌊Y⌋ := ⟨_, rfl⟩
  have h0 := Int.fract_nonneg Y
  have h1 := Int.fract_lt_one Y
  have hY : Y = m + Int.fract Y := by rw [hm]; exact (Int.floor_add_fract Y).symm
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = Int.fract Y := ⟨_, rfl⟩
  rw [← hθ] at h0 h1 hY ⊢
  rw [← hm, second]
  push_cast
  rcases lt_trichotomy r m with h | h | h
  · have h2 : (r : ℝ) + 1 ≤ m := by exact_mod_cast h
    rw [ite_eq_right (by omega), ite_eq_right (by omega), abs_of_nonpos (by linarith), abs_of_nonpos (by linarith),
      abs_of_nonpos (by linarith)]
    ring
  · subst h
    rw [ite_eq_left rfl, ite_eq_right (by omega), abs_of_nonneg (by linarith), abs_of_nonpos (by linarith),
      abs_of_nonpos (by linarith)]
    linarith
  · rcases eq_or_lt_of_le (Int.add_one_le_iff.2 h) with h' | h'
    · have h2 : (r : ℝ) = m + 1 := by rw [← h']; push_cast; ring
      rw [ite_eq_right (by omega), ite_eq_left h'.symm, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith),
        abs_of_nonpos (by linarith)]
      linarith
    · have h2 : (m : ℝ) + 1 + 1 ≤ r := by exact_mod_cast h'
      rw [ite_eq_right (by omega), ite_eq_right (by omega), abs_of_nonneg (by linarith),
        abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      ring

/-- The value at `Y` of the linear interpolation of a function on the integers. -/
def interp (φ : ℤ → ℝ) (Y : ℝ) : ℝ := (1 - Int.fract Y) * φ ⌊Y⌋ + Int.fract Y * φ (⌊Y⌋ + 1)

/-- The second difference of `|r - Y|` against any function: a sum of two terms. -/
lemma hasSum_mul_second_abs_sub (φ : ℤ → ℝ) (Y : ℝ) :
    HasSum (fun r => φ r * second (fun r => |(r : ℝ) - Y|) r) (2 * interp φ Y) := by
  have e : ∀ r : ℤ, φ r * second (fun r => |(r : ℝ) - Y|) r =
      (if r = ⌊Y⌋ then φ ⌊Y⌋ * (2 * (1 - Int.fract Y)) else 0) +
        (if r = ⌊Y⌋ + 1 then φ (⌊Y⌋ + 1) * (2 * Int.fract Y) else 0) := fun r => by
    rw [second_abs_sub, mul_add]
    congr 1 <;> split_ifs with h <;> simp [h]
  have h := (hasSum_ite_eq ⌊Y⌋ (φ ⌊Y⌋ * (2 * (1 - Int.fract Y)))).add
    (hasSum_ite_eq (⌊Y⌋ + 1) (φ (⌊Y⌋ + 1) * (2 * Int.fract Y)))
  have e2 : φ ⌊Y⌋ * (2 * (1 - Int.fract Y)) + φ (⌊Y⌋ + 1) * (2 * Int.fract Y) = 2 * interp φ Y := by
    unfold interp; ring
  rw [e2] at h
  exact h.congr_fun e

/-- `½ Σ_r |r - Y| (D²φ)(r)` is the linear interpolation of `φ` at `Y`. -/
theorem tsum_abs_sub_mul_second (Y : ℝ) {φ : ℤ → ℝ} (hφ : CubeDecay φ) :
    ∑' r : ℤ, |(r : ℝ) - Y| * second φ r = 2 * interp φ Y := by
  rw [(tsum_second_mul (linGrowth_abs_sub Y) hφ).2]
  exact (hasSum_mul_second_abs_sub φ Y).tsum_eq

/-! ### Functions on the line -/

section Scale

variable {f f' f'' : ℝ → ℝ} (h1 : ∀ x, HasDerivAt f (f' x) x) (h2 : ∀ x, HasDerivAt f' (f'' x) x)

include h1 h2 in
/-- The second difference with step `δ` is `δ² f''` at an intermediate point. -/
lemma exists_second_eq (x : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ξ ∈ Set.Ioo (x - δ) (x + δ), f (x + δ) - 2 * f x + f (x - δ) = δ ^ 2 * f'' ξ := by
  have hg : ∀ u, HasDerivAt (fun u => f (u + δ) - f u) (f' (u + δ) - f' u) u := fun u =>
    HasDerivAt.sub (((h1 (u + δ)).comp u ((hasDerivAt_id u).add_const δ)).congr_deriv (mul_one _)) (h1 u)
  obtain ⟨a, ha, ea⟩ := exists_hasDerivAt_eq_slope (fun u => f (u + δ) - f u) _ (by linarith : x - δ < x)
    (fun u _ => (hg u).continuousAt.continuousWithinAt) fun u _ => hg u
  obtain ⟨b, hb, eb⟩ := exists_hasDerivAt_eq_slope f' f'' (by linarith : a < a + δ)
    (fun u _ => (h2 u).continuousAt.continuousWithinAt) fun u _ => h2 u
  refine ⟨b, ⟨by linarith [ha.1, hb.1], by linarith [ha.2, hb.2]⟩, ?_⟩
  rw [eb, add_sub_cancel_left, ea]
  simp only [sub_sub_cancel, sub_add_cancel]
  field_simp; ring

include h1 h2 in
/-- The second difference of `r ↦ f(r/Λ)` when `f''` decays like `(1 + |x|)⁻⁴`. -/
theorem abs_second_scale_le {K : ℝ} (hK : ∀ x, |f'' x| ≤ K / (1 + |x|) ^ 4) {Λ : ℝ} (hΛ : 1 ≤ Λ) (r : ℤ) :
    |second (fun r => f ((r : ℝ) / Λ)) r| ≤ 16 * K / Λ ^ 2 / (1 + |(r : ℝ)| / Λ) ^ 4 := by
  have hΛ0 : 0 < Λ := by linarith
  have hK0 : 0 ≤ K := by
    have := (abs_nonneg _).trans (hK 0)
    simpa using this
  obtain ⟨ξ, hξ, e⟩ := exists_second_eq h1 h2 ((r : ℝ) / Λ) (inv_pos.2 hΛ0)
  have e2 : second (fun r => f ((r : ℝ) / Λ)) r = Λ⁻¹ ^ 2 * f'' ξ := by
    rw [← e, second]; push_cast
    rw [add_div, sub_div, one_div]
  have hΛ1 : Λ⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hΛ
  have h3 : |(r : ℝ)| / Λ ≤ |ξ| + 1 := by
    have e3 : |(r : ℝ)| / Λ = |(r : ℝ) / Λ| := by rw [abs_div, abs_of_pos hΛ0]
    rw [e3]
    have h4 : |(r : ℝ) / Λ - ξ| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith [hξ.1, hξ.2]
    have := abs_sub_abs_le_abs_sub ((r : ℝ) / Λ) ξ
    linarith
  have h5 : (1 + |(r : ℝ)| / Λ) ^ 4 ≤ 16 * (1 + |ξ|) ^ 4 := by
    have : (1 + |(r : ℝ)| / Λ) ≤ 2 * (1 + |ξ|) := by linarith [abs_nonneg ξ]
    calc _ ≤ (2 * (1 + |ξ|)) ^ 4 := pow_le_pow_left₀ (by positivity) this 4
      _ = _ := by ring
  rw [e2, abs_mul, abs_of_nonneg (by positivity)]
  calc Λ⁻¹ ^ 2 * |f'' ξ| ≤ Λ⁻¹ ^ 2 * (K / (1 + |ξ|) ^ 4) := mul_le_mul_of_nonneg_left (hK ξ) (by positivity)
    _ ≤ Λ⁻¹ ^ 2 * (16 * K / (1 + |(r : ℝ)| / Λ) ^ 4) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
    _ = _ := by rw [inv_pow]; field_simp

include h1 in
/-- The linear interpolation of `r ↦ f(r/Λ)` at `Y` is close to `f(Y/Λ)`. -/
theorem abs_interp_sub_le {K : ℝ} (hK : ∀ x, |f' x| ≤ K) {Λ : ℝ} (hΛ : 0 < Λ) (Y : ℝ) :
    |((1 - Int.fract Y) * f ((⌊Y⌋ : ℝ) / Λ) + Int.fract Y * f (((⌊Y⌋ + 1 : ℤ) : ℝ) / Λ)) - f (Y / Λ)| ≤ K / Λ := by
  have hlip : ∀ x y : ℝ, |f x - f y| ≤ K * |x - y| := fun x y => by
    have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := Set.univ) (f := f) (f' := f')
      (fun x _ => (h1 x).hasDerivWithinAt) (fun x _ => hK x) convex_univ (Set.mem_univ y) (Set.mem_univ x)
    simpa [Real.norm_eq_abs] using this
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK 0)
  have h0 := Int.fract_nonneg Y
  have h1' := (Int.fract_lt_one Y).le
  have hY := Int.floor_add_fract Y
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = Int.fract Y := ⟨_, rfl⟩
  rw [← hθ] at h0 h1' hY ⊢
  have b : ∀ z : ℝ, |z - Y| ≤ 1 → |f (z / Λ) - f (Y / Λ)| ≤ K / Λ := fun z hz => by
    refine (hlip _ _).trans ?_
    rw [← sub_div, abs_div, abs_of_pos hΛ, mul_div_assoc']
    exact div_le_div_of_nonneg_right (mul_le_of_le_one_right hK0 hz) hΛ.le
  have b1 := b ⌊Y⌋ (by rw [abs_le]; constructor <;> linarith)
  have b2 := b ((⌊Y⌋ + 1 : ℤ) : ℝ) (by push_cast; rw [abs_le]; constructor <;> linarith)
  have e : ((1 - θ) * f ((⌊Y⌋ : ℝ) / Λ) + θ * f (((⌊Y⌋ + 1 : ℤ) : ℝ) / Λ)) - f (Y / Λ) =
      (1 - θ) * (f ((⌊Y⌋ : ℝ) / Λ) - f (Y / Λ)) + θ * (f (((⌊Y⌋ + 1 : ℤ) : ℝ) / Λ) - f (Y / Λ)) := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg h0, abs_of_nonneg (by linarith : 0 ≤ 1 - θ)]
  nlinarith [mul_le_mul_of_nonneg_left b1 (by linarith : 0 ≤ 1 - θ), mul_le_mul_of_nonneg_left b2 h0]

/-- The lattice function `r ↦ f(r/Λ)` decays when `f` does. -/
lemma cubeDecay_scale {K : ℝ} (hK : ∀ x, |f x| ≤ K / (1 + |x|) ^ 3) {Λ : ℝ} (hΛ : 1 ≤ Λ) :
    CubeDecay fun r : ℤ => f ((r : ℝ) / Λ) := by
  have hΛ0 : 0 < Λ := by linarith
  have hK0 : 0 ≤ K := by
    have := (abs_nonneg _).trans (hK 0)
    simpa using this
  refine ⟨K * Λ ^ 3, fun r => (hK _).trans ?_⟩
  rw [abs_div, abs_of_pos hΛ0, div_le_div_iff₀ (by positivity) (by positivity), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hK0
  rw [← mul_pow]
  refine pow_le_pow_left₀ (by positivity) ?_ 3
  rw [mul_add, mul_one, mul_div_cancel₀ _ hΛ0.ne']
  linarith

end Scale

/-! ### A lattice sum -/

private def gInv (Λ : ℝ) (n : ℕ) : ℝ := 1 / (1 + ((n : ℝ) + 1) / Λ) ^ 2

private lemma gInv_step {Λ : ℝ} (hΛ : 0 < Λ) (n : ℕ) :
    gInv Λ n ≤ Λ ^ 2 / (Λ + n) - Λ ^ 2 / (Λ + (n + 1 : ℕ)) := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have e : gInv Λ n = Λ ^ 2 / (Λ + (n + 1)) ^ 2 := by unfold gInv; field_simp
  have e2 : Λ ^ 2 / (Λ + n) - Λ ^ 2 / (Λ + (n + 1 : ℕ)) = Λ ^ 2 / ((Λ + n) * (Λ + (n + 1))) := by
    push_cast
    have h1 : Λ + n ≠ 0 := by positivity
    have h2 : Λ + (n + 1) ≠ 0 := by positivity
    field_simp; ring
  rw [e, e2]
  refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
  nlinarith

private lemma gInv_sum {Λ : ℝ} (hΛ : 0 < Λ) (n : ℕ) : ∑ i ∈ Finset.range n, gInv Λ i ≤ Λ := by
  have h : ∀ n : ℕ, ∑ i ∈ Finset.range n, gInv Λ i ≤ Λ - Λ ^ 2 / (Λ + n) := by
    intro n
    induction n with
    | zero =>
      rw [Finset.range_zero, Finset.sum_empty, Nat.cast_zero, add_zero, pow_two, mul_div_assoc, div_self hΛ.ne',
        mul_one, sub_self]
    | succ n ih =>
      rw [Finset.sum_range_succ]
      have := gInv_step hΛ n
      linarith
  refine (h n).trans ?_
  have : 0 ≤ Λ ^ 2 / (Λ + n) := by positivity
  linarith

/-- The sum over the integers of an even function. -/
private lemma hasSum_even {F : ℤ → ℝ} {g : ℕ → ℝ} (hg : Summable g) (h1 : ∀ n : ℕ, F (n + 1 : ℕ) = g n)
    (h2 : ∀ n : ℕ, F (-((n : ℤ) + 1)) = g n) : HasSum F (∑' n, g n + F 0 + ∑' n, g n) := by
  have hs1 : HasSum (fun n : ℕ => F n) (∑' n, g n + F 0) := by
    have h : HasSum (fun n : ℕ => F (n + 1 : ℕ)) (∑' n, g n) := by simp only [h1]; exact hg.hasSum
    have h' := (hasSum_nat_add_iff (f := fun n : ℕ => F n) 1).1 h
    simpa using h'
  have hs2 : HasSum (fun n : ℕ => F (-((n : ℤ) + 1))) (∑' n, g n) := by simp only [h2]; exact hg.hasSum
  exact hs1.of_nat_of_neg_add_one hs2

/-- `Σ_r (1 + |r|/Λ)⁻² ≤ 3Λ` for `Λ ≥ 1`. -/
theorem tsum_inv_sq_le {Λ : ℝ} (hΛ : 1 ≤ Λ) :
    (Summable fun r : ℤ => 1 / (1 + |(r : ℝ)| / Λ) ^ 2) ∧ ∑' r : ℤ, 1 / (1 + |(r : ℝ)| / Λ) ^ 2 ≤ 3 * Λ := by
  have hΛ0 : 0 < Λ := by linarith
  have hg0 : ∀ n, 0 ≤ gInv Λ n := fun n => by unfold gInv; positivity
  have hgs : Summable (gInv Λ) := summable_of_sum_range_le hg0 (gInv_sum hΛ0)
  have hgle : ∑' n, gInv Λ n ≤ Λ := Real.tsum_le_of_sum_range_le hg0 (gInv_sum hΛ0)
  have h := hasSum_even (F := fun r : ℤ => 1 / (1 + |(r : ℝ)| / Λ) ^ 2) hgs
    (fun n => by
      unfold gInv
      rw [Int.cast_natCast, Nat.cast_add_one, abs_of_nonneg (by positivity)])
    (fun n => by
      unfold gInv
      rw [Int.cast_neg, abs_neg, Int.cast_add, Int.cast_natCast, Int.cast_one, abs_of_nonneg (by positivity)])
  refine ⟨h.summable, h.tsum_eq.trans_le ?_⟩
  have h0 : 1 / (1 + |((0 : ℤ) : ℝ)| / Λ) ^ 2 = 1 := by simp
  rw [h0]
  linarith

end Kpz.Singlet
