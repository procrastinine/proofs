import Kpz.Singlet.Gauss.Tail

/-!
# The error of the profile on all scales

Let `e_t(r) = h_t(r) - E|r - 𝔑/v|` be the difference between the height function of a Noether charge of the
singlet-projector chain and its approximation by the depth difference. For `t ≥ 1` and every `m`

  `|e_t(r)| ≤ C (1 + |r|)^{3/4} (1 + |r|/√t)^{-m}`      (`exists_profErr_le`),

by `exists_height_error` for `|r| ≤ √t` and by the geometric mean of this bound with the tail bounds for larger `|r|`.
After a summation by parts this compares `Σ_x f(x) c_t(x)` with the mean of `f(𝔑/v)` for functions `f` of polynomial
growth (`exists_sum_compare`).
-/

noncomputable section

open Filter Topology MeasureTheory Kpz.Setting Kpz.Rows Kpz.TraceState Matrix
open scoped InnerProductSpace ComplexConjugate

namespace Kpz.Singlet

variable {d : ℕ} [NeZero d]

/-- **Tail of the height function** (lem:profile-tail (ii)): `|h_t(r) - |r|| ≤ C |r| (√t/|r|)^k` for `|r| ≥ √t ≥ 1`. -/
theorem exists_height_far (hd : 3 ≤ d) (k : ℕ) (hk : 1 ≤ k) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {J X : Matrix (Fin d) (Fin d) ℂ}, IsCharge J X → ∀ (t : ℝ) (r : ℤ), 1 ≤ t → √t ≤ |(r : ℝ)| →
      |height (sBond J) X t r - (|(r : ℝ)|)| ≤ C * (|(r : ℝ)| * (√t / |(r : ℝ)|) ^ k) := by
  obtain ⟨C, hC, h⟩ := exists_height_tail (d := d) hd k hk
  obtain ⟨A, hA1, hA⟩ := profN_spec (d := d) hd
  refine ⟨C * (3 * A) ^ k, by positivity, ?_⟩
  intro J X hX t r ht hr
  obtain ⟨s, hs⟩ : ∃ s, s = √t := ⟨_, rfl⟩
  have hs1 : 1 ≤ s := by rw [hs]; exact Real.one_le_sqrt.2 ht
  have hst : s ^ 2 = t := by rw [hs]; exact Real.sq_sqrt (by linarith)
  obtain ⟨a, ha⟩ : ∃ a : ℕ, a = r.natAbs := ⟨_, rfl⟩
  have har : |(r : ℝ)| = a := by
    rw [ha, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  have hh : height (sBond J) X t r = height (sBond J) X t (a : ℤ) := by
    rcases Int.natAbs_eq r with h' | h'
    · rw [h', ← ha]
    · rw [h', ← ha, singlet_height_neg hX.unitary hX.herm hX.ne_zero hX.skew]
  rw [har, ← hs] at hr
  rw [hh, har, ← hs]
  have ha1 : (1 : ℝ) ≤ a := hs1.trans hr
  have ha1' : 1 ≤ a := by exact_mod_cast ha1
  have ha0 : (0 : ℝ) < a := by linarith
  obtain ⟨n1, n2, n3⟩ := hA t ht
  obtain ⟨n, hn⟩ : ∃ n, n = max (profN d t) (a + 1) := ⟨_, rfl⟩
  have hnN : (profN d t : ℝ) ≤ n := by exact_mod_cast (hn ▸ le_max_left _ _ : profN d t ≤ n)
  have h1 := h hX t (n := n) (r := a) (n1.trans hnN) ha1' (hn ▸ le_max_right _ _)
  refine h1.trans ?_
  rw [mul_div_assoc, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hC
  have hsa : s / a ≤ 1 := (div_le_one ha0).2 hr
  have key : (n : ℝ) + 1 ≤ 3 * A * (s * a) := by
    rcases le_total (a + 1) (profN d t) with h' | h'
    · rw [hn, max_eq_left h']
      have : s ^ 2 ≤ s * a := by rw [pow_two]; exact mul_le_mul_of_nonneg_left hr (by linarith)
      rw [hst] at this
      nlinarith
    · rw [hn, max_eq_right h']
      push_cast
      have : (a : ℝ) ≤ s * a := le_mul_of_one_le_left ha0.le hs1
      nlinarith
  have hpow : (a : ℝ) ^ (2 * k - 1) * a = (a : ℝ) ^ (2 * k) := by rw [← pow_succ]; congr 1; omega
  rw [div_le_iff₀ (by positivity)]
  calc ((n : ℝ) + 1) ^ k ≤ (3 * A * (s * a)) ^ k := pow_le_pow_left₀ (by positivity) key k
    _ = (3 * A) ^ k * ((s / a) ^ k * (a : ℝ) ^ (2 * k)) := by
        rw [mul_pow, pow_mul, ← mul_pow (s / a)]
        congr 2; field_simp
    _ = _ := by rw [← hpow]; ring

omit [NeZero d] in
/-- The mean of the depth difference is zero. -/
lemma pairAvg_depY (n : ℕ) (t : ℝ) : pairAvg (d := d) (L := 2 * n) t (depY n) = 0 := by
  have e : pairAvg (d := d) (L := 2 * n) t (depY n) = pairAvg (d := d) (L := 2 * n) t
      (fun w w' => (vel d)⁻¹ * ((dep w' n : ℝ) + (-1) * dep w n)) := by
    congr 1; funext w w'; unfold depY; rw [div_eq_inv_mul]; ring
  rw [e, pairAvg_mul_left, pairAvg_add, pairAvg_mul_left, pairAvg_snd t fun w : Config d (2 * n) => (dep w n : ℝ),
    pairAvg_fst t fun w : Config d (2 * n) => (dep w n : ℝ)]
  ring

/-- `| |r - Y| - |r| + sgn(r) Y | ≤ 2 (|Y| - |r|)₊`, bounded by a high power of `Y/r`. -/
lemma abs_abs_sub_sub_le {r Y : ℝ} (hr : r ≠ 0) (k : ℕ) (hk : 1 ≤ k) :
    |(|r - Y|) - |r| + SignType.sign r * Y| ≤ 2 * (|r| * (|Y| / |r|) ^ (2 * k)) := by
  have hr0 : 0 < |r| := abs_pos.2 hr
  by_cases h : |Y| ≤ |r|
  · have e : |r - Y| - |r| + SignType.sign r * Y = 0 := by
      rcases lt_or_gt_of_ne hr with h' | h'
      · rw [abs_of_neg h'] at h ⊢
        rw [sign_neg h', abs_of_nonpos (by linarith [(abs_le.1 h).1])]; simp
      · rw [abs_of_pos h'] at h ⊢
        rw [sign_pos h', abs_of_nonneg (by linarith [(abs_le.1 h).2])]; simp
    rw [e, abs_zero]; positivity
  · rw [not_le] at h
    have h1 : 1 ≤ |Y| / |r| := (one_le_div hr0).2 h.le
    have h2 : |Y| ≤ |r| * (|Y| / |r|) ^ (2 * k) := by
      calc |Y| = |r| * (|Y| / |r|) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left (le_self_pow₀ h1 (by omega)) hr0.le
    have h3 : |SignType.sign r * Y| = |Y| := by
      rcases lt_or_gt_of_ne hr with h' | h'
      · rw [sign_neg h']; simp
      · rw [sign_pos h']; simp
    refine (abs_add_le _ _).trans ?_
    rw [h3]
    have h4 : |(|r - Y|) - (|r|)| ≤ |Y| := by
      have := abs_abs_sub_abs_le (r - Y) r
      rwa [show r - Y - r = -Y by ring, abs_neg] at this
    linarith

/-- The mean of `|r - Y|` for large `r`. -/
theorem exists_depY_far (hd : 3 ≤ d) (k : ℕ) (hk : 1 ≤ k) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (t : ℝ) (r : ℤ), 1 ≤ t →
    √t ≤ |(r : ℝ)| → |pairAvg (d := d) (L := 2 * profN d t) t (fun w w' => |(r : ℝ) - depY (profN d t) w w'|) -
      (|(r : ℝ)|)| ≤ C * (|(r : ℝ)| * (√t / |(r : ℝ)|) ^ k) := by
  have hv3 := vel_ge_third hd
  have hv : 0 < vel d := by linarith
  have hd0 : 0 < d := by omega
  obtain ⟨C, hC, h⟩ := pairAvg_depDiff_rpow_le (d := d) (by omega) (s := ((2 * k : ℕ) : ℝ))
    (by exact_mod_cast (by omega : 0 < 2 * k))
  obtain ⟨A, hA1, hA⟩ := profN_spec (d := d) hd
  refine ⟨2 * ((vel d)⁻¹ ^ (2 * k) * (C * A ^ k)), by positivity, fun t r ht hr => ?_⟩
  obtain ⟨n, hn⟩ : ∃ n, n = profN d t := ⟨_, rfl⟩
  obtain ⟨n1, n2, n3⟩ := hA t ht
  rw [← hn] at n1 n2 n3 ⊢
  have hs1 : 1 ≤ √t := Real.one_le_sqrt.2 ht
  have hst : √t ^ 2 = t := Real.sq_sqrt (by linarith)
  have hr0 : 0 < |(r : ℝ)| := by linarith
  have hrne : (r : ℝ) ≠ 0 := abs_pos.1 hr0
  have h1 : pairAvg (d := d) (L := 2 * n) t (fun w w' => |(r : ℝ) - depY n w w'|) - |(r : ℝ)| =
      pairAvg (d := d) (L := 2 * n) t (fun w w' =>
        |(r : ℝ) - depY n w w'| + ((-|(r : ℝ)|) + SignType.sign (r : ℝ) * depY n w w')) := by
    rw [pairAvg_add, pairAvg_add, pairAvg_const hd0, pairAvg_mul_left]
    have := pairAvg_depY (d := d) n t
    rw [this]; ring
  have h2 : |pairAvg (d := d) (L := 2 * n) t (fun w w' =>
        |(r : ℝ) - depY n w w'| + ((-|(r : ℝ)|) + SignType.sign (r : ℝ) * depY n w w'))| ≤
      pairAvg (d := d) (L := 2 * n) t (fun w w' => 2 * (|(r : ℝ)| * ((vel d)⁻¹ / |(r : ℝ)|) ^ (2 * k)) *
        |(dep w' n : ℝ) - dep w n| ^ ((2 * k : ℕ) : ℝ)) := by
    have h3 := abs_pairAvg_sub_le t (fun w w' : Config d (2 * n) =>
      |(r : ℝ) - depY n w w'| + ((-|(r : ℝ)|) + SignType.sign (r : ℝ) * depY n w w')) (fun _ _ => 0)
    rw [pairAvg_const hd0, sub_zero] at h3
    refine h3.trans (pairAvg_mono t fun w w' => ?_)
    have h4 := abs_abs_sub_sub_le (Y := depY n w w') hrne k hk
    rw [sub_zero, ← add_assoc, ← sub_eq_add_neg]
    refine h4.trans (le_of_eq ?_)
    rw [Real.rpow_natCast]
    unfold depY
    rw [abs_div, abs_of_pos hv, mul_assoc, mul_assoc, ← mul_pow]
    congr 3; field_simp
  rw [h1]
  refine h2.trans ?_
  rw [pairAvg_mul_left]
  have h5 := h (2 * n) t n (by omega)
  have e1 : ((n : ℝ) + 1) ^ (((2 * k : ℕ) : ℝ) / 2) = ((n : ℝ) + 1) ^ k := by
    rw [← Real.rpow_natCast]; congr 1; push_cast; ring
  rw [e1] at h5
  have h6 : ((n : ℝ) + 1) ^ k ≤ A ^ k * √t ^ (2 * k) := by
    rw [pow_mul, hst, ← mul_pow]; exact pow_le_pow_left₀ (by positivity) n3 k
  have h7 : (√t / |(r : ℝ)|) ^ (2 * k) ≤ (√t / |(r : ℝ)|) ^ k :=
    pow_le_pow_of_le_one (by positivity) ((div_le_one hr0).2 hr) (by omega)
  calc _ ≤ 2 * (|(r : ℝ)| * ((vel d)⁻¹ / |(r : ℝ)|) ^ (2 * k)) * (C * (A ^ k * √t ^ (2 * k))) :=
        mul_le_mul_of_nonneg_left (h5.trans (mul_le_mul_of_nonneg_left h6 hC)) (by positivity)
    _ = 2 * ((vel d)⁻¹ ^ (2 * k) * (C * A ^ k)) * (|(r : ℝ)| * (√t / |(r : ℝ)|) ^ (2 * k)) := by
        rw [div_pow, div_pow]; ring
    _ ≤ _ := by gcongr

/-- **lem:profile-tail (i)**: `h_t(r) - r = 2 Σ_x (x - r)₊ c_t(x)` for every integer `r`. -/
theorem height_excess_eq {J X : Matrix (Fin d) (Fin d) ℂ} (hX : IsCharge J X) (t : ℝ) {r : ℤ} :
    height (sBond J) X t r - r = 2 * ∑' x : ℤ, max ((x : ℝ) - r) 0 * (sBond J).ct X t x := by
  have hs := height_summable (sBond J) hX.traceless t r
  have hs0 := ct_summable' (sBond J) hX.traceless t
  have hs1 : Summable fun x : ℤ => (x : ℝ) * (sBond J).ct X t x := by
    refine ((height_summable (sBond J) hX.traceless t 0).norm).of_norm_bounded fun x => ?_
    rw [norm_mul, norm_mul, Int.cast_zero, zero_sub, abs_neg, norm_abs_eq_norm]
  have hodd : ∑' x : ℤ, (x : ℝ) * (sBond J).ct X t x = 0 := by
    have h := (Equiv.neg ℤ).tsum_eq fun x : ℤ => (x : ℝ) * (sBond J).ct X t x
    have h2 : ∀ x : ℤ, (((Equiv.neg ℤ) x : ℤ) : ℝ) * (sBond J).ct X t ((Equiv.neg ℤ) x) =
        -((x : ℝ) * (sBond J).ct X t x) := fun x => by
      rw [Equiv.neg_apply, singlet_ct_neg hX.unitary hX.herm hX.ne_zero hX.skew]; push_cast; ring
    rw [tsum_congr h2, tsum_neg] at h
    linarith
  have hsum := (sBond J).ct_sum hX.conserves hX.herm hX.ne_zero hX.traceless t
  have e : ∀ x : ℤ, 2 * (max ((x : ℝ) - r) 0 * (sBond J).ct X t x) =
      |(r : ℝ) - x| * (sBond J).ct X t x - ((r : ℝ) * (sBond J).ct X t x - (x : ℝ) * (sBond J).ct X t x) := fun x => by
    rcases le_total (x : ℝ) r with h | h
    · rw [max_eq_right (by linarith), abs_of_nonneg (by linarith)]; ring
    · rw [max_eq_left (by linarith), abs_of_nonpos (by linarith)]; ring
  rw [← tsum_mul_left, tsum_congr e, hs.tsum_sub ((hs0.mul_left _).sub hs1), (hs0.mul_left _).tsum_sub hs1,
    tsum_mul_left, hsum, hodd]
  unfold height; ring

/-- **lem:profile-tail**: bounds for `φ_t(r) = h_t(r) - |r|` and `ψ_t(r) = E|r - 𝔑/v| - |r|` at all `r`, for `t ≥ 1`:
the sum of their absolute values is at most `C (√t + |r|)`, and at most `C |r| (√t/|r|)^k` for `r ≠ 0`. -/
theorem exists_height_excess_le (hd : 3 ≤ d) (k : ℕ) (hk : 1 ≤ k) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {J X : Matrix (Fin d) (Fin d) ℂ}, IsCharge J X → ∀ (t : ℝ) (r : ℤ), 1 ≤ t →
      |height (sBond J) X t r - (|(r : ℝ)|)| + |pairAvg (d := d) (L := 2 * profN d t) t
        (fun w w' => |(r : ℝ) - depY (profN d t) w w'|) - (|(r : ℝ)|)| ≤ C * (√t + |(r : ℝ)|) ∧
      (r ≠ 0 → |height (sBond J) X t r - (|(r : ℝ)|)| + |pairAvg (d := d) (L := 2 * profN d t) t
        (fun w w' => |(r : ℝ) - depY (profN d t) w w'|) - (|(r : ℝ)|)| ≤
          C * (|(r : ℝ)| * (√t / |(r : ℝ)|) ^ k)) := by
  have hv3 := vel_ge_third hd
  have hv : 0 < vel d := by linarith
  have hd0 : 0 < d := by omega
  obtain ⟨_, C₁, _, _, hC₁, _, h₁⟩ := singlet_X1_bounds (d := d) hd
  obtain ⟨C₂, hC₂, h₂⟩ := pairAvg_depDiff_rpow_le (d := d) (by omega) one_pos
  obtain ⟨A, hA1, hA⟩ := profN_spec (d := d) hd
  obtain ⟨C₃, hC₃, h₃⟩ := exists_height_far (d := d) hd k hk
  obtain ⟨C₄, hC₄, h₄⟩ := exists_depY_far (d := d) hd k hk
  obtain ⟨B, hB⟩ : ∃ B, B = 2 * C₁ * √2 + 3 + (vel d)⁻¹ * (C₂ * √A) := ⟨_, rfl⟩
  have hB0 : 0 ≤ B := by rw [hB]; positivity
  refine ⟨2 * B + C₃ + C₄, by positivity, ?_⟩
  intro J X hX t r ht
  have ht0 : 0 < t := by linarith
  have hst : 1 ≤ √t := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt ht
  obtain ⟨n1, n2, n3⟩ := hA t ht
  obtain ⟨n, hn⟩ : ∃ n, n = profN d t := ⟨_, rfl⟩
  have hr0 := abs_nonneg (r : ℝ)
  -- the linear bound
  have hφ : |height (sBond J) X t r - (|(r : ℝ)|)| ≤ (2 * C₁ * √2) * √t + 3 * |(r : ℝ)| := by
    obtain ⟨b1, b2⟩ := height_bounds (sBond J) hX.conserves hX.herm hX.ne_zero hX.traceless t r
    have b3 := (h₁ J X hX.unitary hX.herm hX.ne_zero hX.skew t).1
    rw [← height_zero, abs_of_pos ht0] at b3
    have b4 : √(1 + t) ≤ √2 * √t := by
      rw [← Real.sqrt_mul (by norm_num)]; exact Real.sqrt_le_sqrt (by linarith)
    have b5 := b3.trans (mul_le_mul_of_nonneg_left b4 hC₁.le)
    have b6 : 0 ≤ (2 * C₁ * √2) * √t := by positivity
    rw [abs_le]; constructor <;> linarith
  have hψ : |pairAvg (d := d) (L := 2 * n) t (fun w w' => |(r : ℝ) - depY n w w'|) - (|(r : ℝ)|)| ≤
      (vel d)⁻¹ * (C₂ * √A) * √t := by
    rw [← pairAvg_const (d := d) (L := 2 * n) hd0 t |(r : ℝ)|]
    refine (abs_pairAvg_sub_le _ _ _).trans ((pairAvg_mono t (g := fun w w' => (vel d)⁻¹ *
      |(dep w' n : ℝ) - dep w n| ^ (1 : ℝ)) fun w w' => ?_).trans ?_)
    · refine (abs_abs_sub_abs_le _ _).trans (le_of_eq ?_)
      unfold depY
      rw [Real.rpow_one, show (r : ℝ) - ((dep w' n : ℝ) - dep w n) / vel d - r = -(((dep w' n : ℝ) - dep w n) / vel d) by
        ring, abs_neg, abs_div, abs_of_pos hv]; ring
    · rw [pairAvg_mul_left]
      have b1 := h₂ (2 * n) t n (by omega)
      rw [← Real.sqrt_eq_rpow] at b1
      have b2 : √((n : ℝ) + 1) ≤ √A * √t := by
        rw [← Real.sqrt_mul (by linarith)]; exact Real.sqrt_le_sqrt (by rw [hn]; exact n3)
      refine (mul_le_mul_of_nonneg_left (b1.trans (mul_le_mul_of_nonneg_left b2 hC₂)) (by positivity)).trans
        (le_of_eq (by ring))
  rw [← hn]
  have hlin : |height (sBond J) X t r - (|(r : ℝ)|)| + |pairAvg (d := d) (L := 2 * n) t
      (fun w w' => |(r : ℝ) - depY n w w'|) - (|(r : ℝ)|)| ≤ B * (√t + |(r : ℝ)|) := by
    refine (add_le_add hφ hψ).trans ?_
    have b1 : 0 ≤ (2 * C₁ * √2 + (vel d)⁻¹ * (C₂ * √A)) * |(r : ℝ)| := by positivity
    rw [hB]; nlinarith
  refine ⟨hlin.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity)), fun hr => ?_⟩
  have hrpos : 0 < |(r : ℝ)| := abs_pos.2 (Int.cast_ne_zero.2 hr)
  have hE : 0 ≤ |(r : ℝ)| * (√t / |(r : ℝ)|) ^ k := by positivity
  rcases le_total (√t) |(r : ℝ)| with h | h
  · have b1 := h₃ hX t r ht h
    have b2 := h₄ t r ht h
    rw [← hn] at b2
    nlinarith
  · refine hlin.trans ?_
    have b1 : 1 ≤ √t / |(r : ℝ)| := (one_le_div hrpos).2 h
    have b2 : √t ≤ |(r : ℝ)| * (√t / |(r : ℝ)|) ^ k := by
      calc √t = |(r : ℝ)| * (√t / |(r : ℝ)|) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left (le_self_pow₀ b1 (by omega)) hrpos.le
    nlinarith [mul_le_mul_of_nonneg_left b2 hB0]

/-- The difference between the height function and the mean of `|r - 𝔑/v|`. -/
def profErr (J X : Matrix (Fin d) (Fin d) ℂ) (t : ℝ) (r : ℤ) : ℝ :=
  height (sBond J) X t r - pairAvg (d := d) (L := 2 * profN d t) t (fun w w' => |(r : ℝ) - depY (profN d t) w w'|)

/-- **The error of the profile on all scales**: `|e_t(r)| ≤ C (1 + |r|)^{3/4} (1 + |r|/√t)^{-m}` for `t ≥ 1`. -/
theorem exists_profErr_le (hd : 3 ≤ d) (m : ℕ) (hm : 1 ≤ m) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {J X : Matrix (Fin d) (Fin d) ℂ}, IsCharge J X → ∀ (t : ℝ) (r : ℤ), 1 ≤ t →
      |profErr J X t r| ≤ C * ((1 + |(r : ℝ)|) ^ (3 / 4 : ℝ) / (1 + |(r : ℝ)| / √t) ^ m) := by
  obtain ⟨C₀, hC₀, h₀⟩ := exists_height_error (d := d) hd
  obtain ⟨C₁, hC₁, h₁⟩ := exists_height_far (d := d) hd (2 * m) (by omega)
  obtain ⟨C₂, hC₂, h₂⟩ := exists_depY_far (d := d) hd (2 * m) (by omega)
  obtain ⟨A, hA1, hA⟩ := profN_spec (d := d) hd
  obtain ⟨B, hB⟩ : ∃ B, B = max (2 * C₀) (C₁ + C₂) := ⟨_, rfl⟩
  have hB1 : 2 * C₀ ≤ B := hB ▸ le_max_left _ _
  have hB2 : C₁ + C₂ ≤ B := hB ▸ le_max_right _ _
  have hB0 : 0 ≤ B := le_trans (by positivity) hB1
  refine ⟨B * 2 ^ m, by positivity, ?_⟩
  intro J X hX t r ht
  obtain ⟨n1, n2, n3⟩ := hA t ht
  obtain ⟨s, hs⟩ : ∃ s, s = √t := ⟨_, rfl⟩
  have hs1 : 1 ≤ s := by rw [hs]; exact Real.one_le_sqrt.2 ht
  have hs0 : 0 < s := by linarith
  have hst : s ^ 2 = t := by rw [hs]; exact Real.sq_sqrt (by linarith)
  obtain ⟨a, ha⟩ : ∃ a, a = |(r : ℝ)| := ⟨_, rfl⟩
  have ha0 : 0 ≤ a := by rw [ha]; positivity
  -- the bound near the origin
  have hnear : a + 1 ≤ profN d t → |profErr J X t r| ≤ B * (1 + a) ^ (1 / 2 : ℝ) := fun h => by
    have h3 : r.natAbs + 1 ≤ profN d t := by
      have : ((r.natAbs : ℤ) : ℝ) + 1 ≤ profN d t := by
        rw [← Int.abs_eq_natAbs, Int.cast_abs, ← ha]; exact h
      exact_mod_cast this
    refine ((h₀ hX t n1 r).1 h3).trans ?_
    rw [← ha, ← Real.sqrt_eq_rpow]
    have h4 : √a ≤ √(1 + a) := Real.sqrt_le_sqrt (by linarith)
    have h5 : 1 ≤ √(1 + a) := Real.one_le_sqrt.2 (by linarith)
    calc C₀ * (1 + √a) ≤ C₀ * (2 * √(1 + a)) := mul_le_mul_of_nonneg_left (by linarith) hC₀
      _ = 2 * C₀ * √(1 + a) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hB1 (by positivity)
  rw [← ha, ← hs]
  by_cases has : a ≤ s
  · -- `|r| ≤ √t`
    have h3 : a + 1 ≤ profN d t := by nlinarith
    have h4 : (1 + a / s) ^ m ≤ 2 ^ m :=
      pow_le_pow_left₀ (by positivity) (by linarith [(div_le_one hs0).2 has]) m
    have h5 : (1 + a) ^ (1 / 2 : ℝ) ≤ (1 + a) ^ (3 / 4 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    refine (hnear h3).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left (h5.trans ?_) hB0
    rw [mul_div_assoc', le_div_iff₀ (by positivity), mul_comm]
    exact mul_le_mul_of_nonneg_right h4 (by positivity)
  · -- `|r| > √t`
    rw [not_le] at has
    have ha1 : 1 < a := lt_of_le_of_lt hs1 has
    have ha0' : 0 < a := by linarith
    have hfar : |profErr J X t r| ≤ B * (a * (s / a) ^ (2 * m)) := by
      have h3 := h₁ hX t r ht (by rw [← hs, ← ha]; exact has.le)
      have h4 := h₂ t r ht (by rw [← hs, ← ha]; exact has.le)
      rw [← hs, ← ha] at h3 h4
      have h5 : |profErr J X t r| ≤ C₁ * (a * (s / a) ^ (2 * m)) + C₂ * (a * (s / a) ^ (2 * m)) := by
        refine le_trans ?_ (add_le_add h3 h4)
        rw [abs_sub_comm (pairAvg _ _)]
        refine le_trans (le_of_eq (congrArg abs ?_)) (abs_add_le _ _)
        unfold profErr; ring
      refine h5.trans ?_
      rw [← add_mul]
      exact mul_le_mul_of_nonneg_right hB2 (by positivity)
    have hu1 : s / a ≤ 1 := (div_le_one ha0').2 has.le
    have hu0 : 0 < s / a := by positivity
    -- the geometric mean of the two bounds
    have key : |profErr J X t r| ≤ B * (a ^ (3 / 4 : ℝ) * (s / a) ^ m) ∨
        |profErr J X t r| ≤ B * ((1 + a) ^ (3 / 4 : ℝ) * (s / a) ^ m) := by
      by_cases h3 : a + 1 ≤ profN d t
      · right
        have h4 := hnear h3
        have h5 : (|profErr J X t r|) ^ 2 ≤ (B * ((1 + a) ^ (3 / 4 : ℝ) * (s / a) ^ m)) ^ 2 := by
          have e1 : ((1 + a) ^ (3 / 4 : ℝ)) ^ 2 = (1 + a) ^ (1 / 2 : ℝ) * (1 + a) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith), ← Real.rpow_add_one (by linarith)]
            norm_num
          calc (|profErr J X t r|) ^ 2 ≤ B * (1 + a) ^ (1 / 2 : ℝ) * (B * (a * (s / a) ^ (2 * m))) := by
                rw [pow_two]; exact mul_le_mul h4 hfar (abs_nonneg _) (by positivity)
            _ ≤ B * (1 + a) ^ (1 / 2 : ℝ) * (B * ((1 + a) * (s / a) ^ (2 * m))) := by
                gcongr; linarith
            _ = B ^ 2 * (((1 + a) ^ (1 / 2 : ℝ) * (1 + a)) * (s / a) ^ (2 * m)) := by ring
            _ = _ := by rw [← e1, mul_pow, mul_pow, pow_mul, pow_right_comm]
        exact le_of_sq_le_sq h5 (by positivity)
      · left
        rw [not_le] at h3
        have h4 : s ^ 2 ≤ a := by rw [hst]; linarith
        refine hfar.trans (mul_le_mul_of_nonneg_left ?_ hB0)
        have h5 : a ^ (1 / 4 : ℝ) * (s / a) ^ m ≤ 1 := by
          have h6 : (s / a) ^ m ≤ s / a := pow_le_of_le_one hu0.le hu1 (by omega)
          have h7 : s ≤ a ^ (1 / 2 : ℝ) := by
            rw [← Real.sqrt_eq_rpow]; exact Real.le_sqrt_of_sq_le h4
          have h8 : a ^ (1 / 4 : ℝ) ≤ a ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le ha1.le (by norm_num)
          calc a ^ (1 / 4 : ℝ) * (s / a) ^ m ≤ a ^ (1 / 2 : ℝ) * (a ^ (1 / 2 : ℝ) / a) := by gcongr; exact h6.trans (by gcongr)
            _ = 1 := by
                rw [mul_div_assoc', ← Real.rpow_add ha0', show (1 / 2 + 1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one,
                  div_self ha0'.ne']
        have e2 : a = a ^ (3 / 4 : ℝ) * a ^ (1 / 4 : ℝ) := by rw [← Real.rpow_add ha0']; norm_num
        calc a * (s / a) ^ (2 * m) = a ^ (3 / 4 : ℝ) * a ^ (1 / 4 : ℝ) * ((s / a) ^ m * (s / a) ^ m) := by
              rw [← e2, two_mul, pow_add]
          _ = a ^ (3 / 4 : ℝ) * (s / a) ^ m * (a ^ (1 / 4 : ℝ) * (s / a) ^ m) := by ring
          _ ≤ _ := mul_le_of_le_one_right (by positivity) h5
    have h6 : |profErr J X t r| ≤ B * ((1 + a) ^ (3 / 4 : ℝ) * (s / a) ^ m) := by
      rcases key with h | h
      · refine h.trans ?_
        gcongr; linarith
      · exact h
    refine h6.trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hB0
    rw [mul_div_assoc', le_div_iff₀ (by positivity)]
    have h7 : (s / a) ^ m * (1 + a / s) ^ m ≤ 2 ^ m := by
      rw [← mul_pow]
      refine pow_le_pow_left₀ (by positivity) ?_ m
      have : s / a * (1 + a / s) = s / a + 1 := by field_simp
      rw [this]; linarith
    calc (1 + a) ^ (3 / 4 : ℝ) * (s / a) ^ m * (1 + a / s) ^ m =
          (1 + a) ^ (3 / 4 : ℝ) * ((s / a) ^ m * (1 + a / s) ^ m) := by ring
      _ ≤ (1 + a) ^ (3 / 4 : ℝ) * 2 ^ m := mul_le_mul_of_nonneg_left h7 (by positivity)
      _ = _ := by ring

/-! ### Lattice sums -/

lemma summable_one_add_rpow {b : ℝ} (hb : 1 < b) : Summable fun r : ℤ => (1 + |(r : ℝ)|) ^ (-b) := by
  refine (Real.summable_abs_int_rpow hb).of_norm_bounded_eventually ?_
  filter_upwards [(Set.finite_singleton (0 : ℤ)).compl_mem_cofinite] with r hr
  have h0 : 0 < |(r : ℝ)| := abs_pos.2 (by exact_mod_cast hr)
  rw [Real.norm_of_nonneg (by positivity)]
  exact Real.rpow_le_rpow_of_nonpos h0 (by linarith) (by linarith)

/-- `Σ_r (1 + |r|)^x (1 + |r|/s)^{-m} ≤ C s^{max(x + 9/8, 0)}` for `s ≥ 1` and `m ≥ x + 9/8`. -/
lemma lattice_sum_le (x : ℝ) {m : ℕ} (hm : max (x + 9 / 8) 0 ≤ m) {s : ℝ} (hs : 1 ≤ s) :
    (Summable fun r : ℤ => (1 + |(r : ℝ)|) ^ x / (1 + |(r : ℝ)| / s) ^ m) ∧
      ∑' r : ℤ, (1 + |(r : ℝ)|) ^ x / (1 + |(r : ℝ)| / s) ^ m ≤
        (∑' r : ℤ, (1 + |(r : ℝ)|) ^ (-(9 / 8) : ℝ)) * s ^ max (x + 9 / 8) 0 := by
  have hs0 : 0 < s := by linarith
  have hsum := summable_one_add_rpow (b := 9 / 8) (by norm_num)
  have hle : ∀ r : ℤ, (1 + |(r : ℝ)|) ^ x / (1 + |(r : ℝ)| / s) ^ m ≤
      (1 + |(r : ℝ)|) ^ (-(9 / 8) : ℝ) * s ^ max (x + 9 / 8) 0 := fun r => by
    obtain ⟨a, ha⟩ : ∃ a, a = |(r : ℝ)| := ⟨_, rfl⟩
    have ha0 : 0 ≤ a := by rw [ha]; positivity
    rw [← ha]
    obtain ⟨y, hy⟩ : ∃ y, y = max (x + 9 / 8) 0 := ⟨_, rfl⟩
    have hy0 : 0 ≤ y := hy ▸ le_max_right _ _
    have hyx : x + 9 / 8 ≤ y := hy ▸ le_max_left _ _
    rw [← hy] at hm ⊢
    have h1 : (1 + a) ^ x ≤ (1 + a) ^ (-(9 / 8) : ℝ) * (1 + a) ^ y := by
      rw [← Real.rpow_add (by linarith)]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    have h2 : 1 + a ≤ s * (1 + a / s) := by
      have : s * (1 + a / s) = s + a := by field_simp
      linarith
    have h3 : (1 + a) ^ y ≤ s ^ y * (1 + a / s) ^ m := by
      calc (1 + a) ^ y ≤ (s * (1 + a / s)) ^ y := Real.rpow_le_rpow (by linarith) h2 hy0
        _ = s ^ y * (1 + a / s) ^ y := Real.mul_rpow hs0.le (by positivity)
        _ ≤ s ^ y * (1 + a / s) ^ (m : ℝ) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact Real.rpow_le_rpow_of_exponent_le (by linarith [div_nonneg ha0 hs0.le]) hm
        _ = _ := by rw [Real.rpow_natCast]
    rw [div_le_iff₀ (by positivity)]
    calc (1 + a) ^ x ≤ (1 + a) ^ (-(9 / 8) : ℝ) * (1 + a) ^ y := h1
      _ ≤ (1 + a) ^ (-(9 / 8) : ℝ) * (s ^ y * (1 + a / s) ^ m) := mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = _ := by ring
  have hs1 := hsum.mul_right (s ^ max (x + 9 / 8) 0)
  have hs2 : Summable fun r : ℤ => (1 + |(r : ℝ)|) ^ x / (1 + |(r : ℝ)| / s) ^ m :=
    Summable.of_nonneg_of_le (fun r => by positivity) hle hs1
  refine ⟨hs2, (hs2.tsum_le_tsum hle hs1).trans (le_of_eq ?_)⟩
  rw [tsum_mul_right]

/-- **Comparison for functions of polynomial growth.** If `|D²φ(r)| ≤ K (1 + |r|)^x` and `φ` grows at most
polynomially, then for `t ≥ 1` the sum `Σ_r φ(r) c_t(r)` converges and differs from the mean of the interpolation of
`φ` at `𝔑/v` by at most `C K (√t)^{max(x + 15/8, 0)}`. -/
theorem exists_sum_compare (hd : 3 ≤ d) (x : ℝ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {J X : Matrix (Fin d) (Fin d) ℂ}, IsCharge J X → ∀ {φ : ℤ → ℝ} {K K' : ℝ} {N : ℕ},
      (∀ r, |second φ r| ≤ K * (1 + |(r : ℝ)|) ^ x) → (∀ r, |φ r| ≤ K' * (1 + |(r : ℝ)|) ^ N) → ∀ t : ℝ, 1 ≤ t →
        (Summable fun r => φ r * (sBond J).ct X t r) ∧
        |∑' r, φ r * (sBond J).ct X t r -
          pairAvg (d := d) (L := 2 * profN d t) t (fun w w' => interp φ (depY (profN d t) w w'))| ≤
            C * K * √t ^ max (x + 15 / 8) 0 := by
  obtain ⟨m, hm⟩ := exists_nat_ge (max (x + 15 / 8) 1)
  have hm1 : 1 ≤ m := by exact_mod_cast (le_max_right _ _).trans hm
  have hmx : max (x + 3 / 4 + 9 / 8) 0 ≤ m := by
    refine max_le ?_ (by positivity)
    linarith [(le_max_left (x + 15 / 8) 1).trans hm]
  obtain ⟨C, hC, h⟩ := exists_profErr_le (d := d) hd m hm1
  obtain ⟨S, hS⟩ : ∃ S, S = ∑' r : ℤ, (1 + |(r : ℝ)|) ^ (-(9 / 8) : ℝ) := ⟨_, rfl⟩
  have hS0 : 0 ≤ S := by rw [hS]; exact tsum_nonneg fun r => by positivity
  refine ⟨C * S / 2, by positivity, ?_⟩
  intro J X hX φ K K' N hφ2 hφ t ht
  have hs1 : 1 ≤ √t := Real.one_le_sqrt.2 ht
  have hs0 : 0 < √t := by linarith
  have hK : 0 ≤ K := by
    have := (abs_nonneg _).trans (hφ2 0)
    simpa using this
  have hK' : 0 ≤ K' := by
    have := (abs_nonneg _).trans (hφ 0)
    simpa using this
  -- the products with the translates are summable
  have hsum : ∀ s : ℤ, Summable fun r => φ r * (height (sBond J) X t (r + s) -
      pairAvg (d := d) (L := 2 * profN d t) t fun w w' => |((r + s : ℤ) : ℝ) - depY (profN d t) w w'|) := fun s => by
    obtain ⟨C', hC', h'⟩ := exists_profErr_le (d := d) hd (N + 3) (by omega)
    refine (summable_inv_one_add_sq.mul_left (K' * (C' * (√t ^ (N + 3) * (1 + |(s : ℝ)|) ^ (N + 2))))).of_norm_bounded
      fun r => ?_
    rw [Real.norm_eq_abs, abs_mul]
    have h1 := h' hX t (r + s) ht
    unfold profErr at h1
    obtain ⟨a, ha⟩ : ∃ a, a = |(r : ℝ)| := ⟨_, rfl⟩
    obtain ⟨b, hb⟩ : ∃ b, b = |((r + s : ℤ) : ℝ)| := ⟨_, rfl⟩
    obtain ⟨g, hg⟩ : ∃ g, g = |(s : ℝ)| := ⟨_, rfl⟩
    have ha0 : 0 ≤ a := by rw [ha]; positivity
    have hb0 : 0 ≤ b := by rw [hb]; positivity
    have hg0 : 0 ≤ g := by rw [hg]; positivity
    have hab : a ≤ b + g := by
      rw [ha, hb, hg]; push_cast
      have := abs_sub ((r : ℝ) + s) s
      rwa [add_sub_cancel_right] at this
    rw [← hb] at h1
    have h2 := hφ r
    rw [← ha] at h2 ⊢
    rw [← hg]
    have h3 : (1 + b) ^ (3 / 4 : ℝ) / (1 + b / √t) ^ (N + 3) ≤ √t ^ (N + 3) * (1 + g) ^ (N + 2) / (1 + a) ^ (N + 2) := by
      have k1 : (1 + b) ^ (3 / 4 : ℝ) ≤ 1 + b := by
        conv_rhs => rw [← Real.rpow_one (1 + b)]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      have k2 : 1 + b ≤ √t * (1 + b / √t) := by
        have : √t * (1 + b / √t) = √t + b := by field_simp
        linarith
      have k3 : 1 + a ≤ (1 + b) * (1 + g) := by nlinarith
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      calc (1 + b) ^ (3 / 4 : ℝ) * (1 + a) ^ (N + 2) ≤ (1 + b) * ((1 + b) * (1 + g)) ^ (N + 2) := by gcongr
        _ = (1 + b) ^ (N + 3) * (1 + g) ^ (N + 2) := by rw [mul_pow]; ring
        _ ≤ (√t * (1 + b / √t)) ^ (N + 3) * (1 + g) ^ (N + 2) := by gcongr
        _ = _ := by rw [mul_pow]; ring
    calc _ ≤ K' * (1 + a) ^ N * (C' * (√t ^ (N + 3) * (1 + g) ^ (N + 2) / (1 + a) ^ (N + 2))) :=
          mul_le_mul h2 (h1.trans (mul_le_mul_of_nonneg_left h3 hC')) (abs_nonneg _) (by positivity)
      _ = _ := by rw [pow_add (1 + a) N 2]; field_simp
  obtain ⟨g1, g2⟩ := sum_profile_eq_of_summable t (depY (d := d) (profN d t)) (hX.second_height t) hsum
  refine ⟨g1, ?_⟩
  obtain ⟨l1, l2⟩ := lattice_sum_le (x + 3 / 4) hmx hs1
  have hterm : ∀ r : ℤ, ‖(height (sBond J) X t r - pairAvg (d := d) (L := 2 * profN d t) t
      fun w w' => |(r : ℝ) - depY (profN d t) w w'|) * second φ r‖ ≤
        C * K * ((1 + |(r : ℝ)|) ^ (x + 3 / 4) / (1 + |(r : ℝ)| / √t) ^ m) := fun r => by
    rw [Real.norm_eq_abs, abs_mul]
    refine (mul_le_mul (h hX t r ht) (hφ2 r) (abs_nonneg _) (by positivity)).trans (le_of_eq ?_)
    rw [Real.rpow_add (by positivity)]; ring
  have h1 := tsum_of_norm_bounded (l1.hasSum.mul_left (C * K)) hterm
  rw [g2.tsum_eq, Real.norm_eq_abs, abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2)] at h1
  rw [← hS, show x + 3 / 4 + 9 / 8 = x + 15 / 8 by ring] at l2
  have h2 := mul_le_mul_of_nonneg_left l2 (by positivity : 0 ≤ C * K)
  have e : C * S / 2 * K * √t ^ max (x + 15 / 8) 0 = C * K * (S * √t ^ max (x + 15 / 8) 0) / 2 := by ring
  rw [e]
  linarith

end Kpz.Singlet
