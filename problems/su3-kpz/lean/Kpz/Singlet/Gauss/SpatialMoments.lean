import Kpz.Singlet.Gauss.Envelope

/-!
# Spatial moments of the profile

For the singlet-projector chains with `d ≥ 3` and every Noether charge, all spatial moments of the charge
correlation are diffusive (thm:singlet-spectral (i), `singlet_spatial_moment`): for every `p > 0`

  `X_p(t)/|t|^{p/2} = Σ_x |x|^p c_t(x)/|t|^{p/2} → E|√(2𝒟) G|^p`,  `G ~ N(0, 1)`.

`exists_sum_compare` with `φ(r) = |r|^p` replaces the sum by the mean of `|𝔑/v|^p`, whose limit is
`tendsto_depth_moment`.
-/

noncomputable section

open Filter Topology MeasureTheory ProbabilityTheory Kpz.Setting Kpz.Rows Kpz.TraceState Matrix
open scoped InnerProductSpace ComplexConjugate

namespace Kpz.Singlet

/-! ### Powers on the lattice -/

/-- `a^p - b^p ≤ p a^{p-1} (a - b)` for `p ≥ 1` and `0 ≤ b ≤ a`. -/
lemma rpow_sub_rpow_le {p a b : ℝ} (hp : 1 ≤ p) (hb : 0 ≤ b) (hab : b ≤ a) :
    a ^ p - b ^ p ≤ p * a ^ (p - 1) * (a - b) := by
  rcases (hb.trans hab).eq_or_lt with ha | ha
  · have : b = 0 := le_antisymm (ha ▸ hab) hb
    rw [← ha, this, sub_self, sub_self, mul_zero]
  · have h1 := one_add_mul_self_le_rpow_one_add (s := b / a - 1) (by have := div_nonneg hb ha.le; linarith) hp
    rw [add_sub_cancel, Real.div_rpow hb ha.le, le_div_iff₀ (Real.rpow_pos_of_pos ha p)] at h1
    have h2 : a ^ p = a ^ (p - 1) * a := by rw [← Real.rpow_add_one ha.ne', sub_add_cancel]
    have h3 : (1 + p * (b / a - 1)) * a ^ p = a ^ p - p * a ^ (p - 1) * (a - b) := by
      rw [h2]; field_simp; ring
    linarith

/-- Values of `|·|^p` at distance at most one. -/
lemma exists_abs_rpow_sub_le {p : ℝ} (hp : 0 < p) : ∃ K : ℝ, 0 ≤ K ∧ ∀ x y : ℝ, |x - y| ≤ 1 →
    |(|x| ^ p) - (|y| ^ p)| ≤ K * (1 + |y| ^ max (p - 1) (p / 2)) := by
  obtain ⟨p', hp'⟩ : ∃ p', p' = max (p - 1) (p / 2) := ⟨_, rfl⟩
  have hp'0 : 0 < p' := by rw [hp']; exact lt_of_lt_of_le (by positivity) (le_max_right _ _)
  have hp1 : p - 1 ≤ p' := hp' ▸ le_max_left _ _
  refine ⟨max 1 (p * 2 ^ p'), by positivity, fun x y hxy => ?_⟩
  rw [← hp']
  have hab : |(|x|) - (|y|)| ≤ 1 := (abs_abs_sub_abs_le x y).trans hxy
  obtain ⟨a, ha⟩ : ∃ a, a = |x| := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = |y| := ⟨_, rfl⟩
  have ha0 : 0 ≤ a := by rw [ha]; positivity
  have hb0 : 0 ≤ b := by rw [hb]; positivity
  rw [← ha, ← hb] at hab ⊢
  have hb1 : 0 ≤ b ^ p' := by positivity
  rcases le_total p 1 with h | h
  · -- `p ≤ 1`
    have hsub : ∀ u v : ℝ, 0 ≤ v → v ≤ u → u - v ≤ 1 → u ^ p - v ^ p ≤ 1 := fun u v hv huv h1 => by
      have h2 := Real.rpow_add_le_add_rpow (sub_nonneg.2 huv) hv hp.le h
      rw [sub_add_cancel] at h2
      have h3 : (u - v) ^ p ≤ 1 := Real.rpow_le_one (sub_nonneg.2 huv) h1 hp.le
      linarith
    have h4 : |a ^ p - b ^ p| ≤ 1 := by
      rcases le_total a b with h' | h'
      · rw [abs_of_nonpos (by linarith [Real.rpow_le_rpow ha0 h' hp.le])]
        have := hsub b a ha0 h' (by linarith [(abs_le.1 hab).1]); linarith
      · rw [abs_of_nonneg (by linarith [Real.rpow_le_rpow hb0 h' hp.le])]
        exact hsub a b hb0 h' (by linarith [(abs_le.1 hab).2])
    refine h4.trans ?_
    have h5 : (1 : ℝ) ≤ max 1 (p * 2 ^ p') := le_max_left _ _
    nlinarith
  · -- `p ≥ 1`
    have hmax : ∀ u v : ℝ, 0 ≤ v → v ≤ u → u - v ≤ 1 → u ≤ 1 + b → u ^ p - v ^ p ≤ p * (1 + b) ^ p' :=
      fun u v hv huv h1 hub => by
      refine (rpow_sub_rpow_le h hv huv).trans ?_
      have h2 : u ^ (p - 1) ≤ (1 + b) ^ p' :=
        (Real.rpow_le_rpow (hv.trans huv) hub (by linarith)).trans
          (Real.rpow_le_rpow_of_exponent_le (by linarith) hp1)
      have h3 : 0 ≤ u ^ (p - 1) := Real.rpow_nonneg (hv.trans huv) _
      calc p * u ^ (p - 1) * (u - v) ≤ p * u ^ (p - 1) * 1 := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ ≤ _ := by rw [mul_one]; exact mul_le_mul_of_nonneg_left h2 hp.le
    have h4 : |a ^ p - b ^ p| ≤ p * (1 + b) ^ p' := by
      rcases le_total a b with h' | h'
      · rw [abs_of_nonpos (by linarith [Real.rpow_le_rpow ha0 h' hp.le])]
        have := hmax b a ha0 h' (by linarith [(abs_le.1 hab).1]) (by linarith); linarith
      · rw [abs_of_nonneg (by linarith [Real.rpow_le_rpow hb0 h' hp.le])]
        exact hmax a b hb0 h' (by linarith [(abs_le.1 hab).2]) (by linarith [(abs_le.1 hab).2])
    have h5 : (1 + b) ^ p' ≤ 2 ^ p' * (1 + b ^ p') := by
      have h6 : 1 + b ≤ 2 * max 1 b := by
        have := le_max_left 1 b; have := le_max_right 1 b; linarith
      have h7 : (max 1 b) ^ p' ≤ 1 + b ^ p' := by
        rcases max_choice 1 b with h' | h' <;> rw [h']
        · rw [Real.one_rpow]; linarith
        · linarith
      calc (1 + b) ^ p' ≤ (2 * max 1 b) ^ p' := Real.rpow_le_rpow (by positivity) h6 hp'0.le
        _ = 2 ^ p' * (max 1 b) ^ p' := Real.mul_rpow (by norm_num) (by positivity)
        _ ≤ _ := mul_le_mul_of_nonneg_left h7 (by positivity)
    refine h4.trans ?_
    calc p * (1 + b) ^ p' ≤ p * (2 ^ p' * (1 + b ^ p')) := mul_le_mul_of_nonneg_left h5 hp.le
      _ = p * 2 ^ p' * (1 + b ^ p') := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

/-- The interpolation of `|·|^p` at `Y` is close to `|Y|^p`. -/
lemma exists_interp_rpow_le {p : ℝ} (hp : 0 < p) : ∃ K : ℝ, 0 ≤ K ∧ ∀ Y : ℝ,
    |interp (fun r : ℤ => |(r : ℝ)| ^ p) Y - |Y| ^ p| ≤ K * (1 + |Y| ^ max (p - 1) (p / 2)) := by
  obtain ⟨K, hK, h⟩ := exists_abs_rpow_sub_le hp
  refine ⟨K, hK, fun Y => ?_⟩
  have h0 := Int.fract_nonneg Y
  have h1 := (Int.fract_lt_one Y).le
  have hY := Int.floor_add_fract Y
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = Int.fract Y := ⟨_, rfl⟩
  rw [← hθ] at h0 h1 hY
  have b1 := h ⌊Y⌋ Y (by rw [abs_le]; constructor <;> linarith)
  have b2 := h ((⌊Y⌋ + 1 : ℤ) : ℝ) Y (by push_cast; rw [abs_le]; constructor <;> linarith)
  unfold interp
  rw [← hθ]
  have e : (1 - θ) * |((⌊Y⌋ : ℤ) : ℝ)| ^ p + θ * |((⌊Y⌋ + 1 : ℤ) : ℝ)| ^ p - |Y| ^ p =
      (1 - θ) * (|((⌊Y⌋ : ℤ) : ℝ)| ^ p - |Y| ^ p) + θ * (|((⌊Y⌋ + 1 : ℤ) : ℝ)| ^ p - |Y| ^ p) := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg h0, abs_of_nonneg (by linarith : 0 ≤ 1 - θ)]
  nlinarith [mul_le_mul_of_nonneg_left b1 (by linarith : 0 ≤ 1 - θ), mul_le_mul_of_nonneg_left b2 h0]

/-- `|D²|·|^p (r)| ≤ K (1 + |r|)^{p-2}`. -/
lemma exists_second_rpow_le {p : ℝ} (hp : 0 < p) : ∃ K : ℝ, ∀ r : ℤ,
    |second (fun r : ℤ => |(r : ℝ)| ^ p) r| ≤ K * (1 + |(r : ℝ)|) ^ (p - 2) := by
  obtain ⟨K₁, hK₁⟩ : ∃ K₁, K₁ = p * |p - 1| * 3 ^ |p - 2| := ⟨_, rfl⟩
  have hK₁0 : 0 ≤ K₁ := by rw [hK₁]; positivity
  obtain ⟨K₂, hK₂⟩ : ∃ K₂ : ℝ, K₂ = 4 * 2 ^ p * 4 := ⟨_, rfl⟩
  have hK₂0 : 0 ≤ K₂ := by rw [hK₂]; positivity
  -- the case of a positive integer
  have hpos : ∀ n : ℕ, 2 ≤ n → |second (fun r : ℤ => |(r : ℝ)| ^ p) n| ≤ K₁ * (1 + (n : ℝ)) ^ (p - 2) := fun n hn => by
    have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have hd1 : ∀ x : ℝ, 0 < x → HasDerivAt (fun x : ℝ => x ^ p) (p * x ^ (p - 1)) x := fun x hx =>
      Real.hasDerivAt_rpow_const (Or.inl hx.ne')
    have hd2 : ∀ x : ℝ, 0 < x → HasDerivAt (fun x : ℝ => p * x ^ (p - 1)) (p * ((p - 1) * x ^ (p - 2))) x := fun x hx => by
      have := (Real.hasDerivAt_rpow_const (p := p - 1) (Or.inl hx.ne')).const_mul p
      rwa [show p - 1 - 1 = p - 2 by ring] at this
    have hg : ∀ u ∈ Set.Icc ((n : ℝ) - 1) n, HasDerivAt (fun u : ℝ => (u + 1) ^ p - u ^ p)
        (p * (u + 1) ^ (p - 1) - p * u ^ (p - 1)) u := fun u hu => by
      have hu0 : 0 < u := by linarith [hu.1]
      exact ((hd1 (u + 1) (by linarith)).comp_add_const u 1).sub (hd1 u hu0)
    obtain ⟨a, ha, ea⟩ := exists_hasDerivAt_eq_slope (fun u : ℝ => (u + 1) ^ p - u ^ p) _
      (by linarith : (n : ℝ) - 1 < n) (fun u hu => (hg u hu).continuousAt.continuousWithinAt)
      fun u hu => hg u ⟨hu.1.le, hu.2.le⟩
    have ha0 : 0 < a := by linarith [ha.1]
    obtain ⟨b, hb, eb⟩ := exists_hasDerivAt_eq_slope (fun x : ℝ => p * x ^ (p - 1)) _ (by linarith : a < a + 1)
      (fun u hu => (hd2 u (by linarith [hu.1])).continuousAt.continuousWithinAt) fun u hu => hd2 u (by linarith [hu.1])
    have hb0 : 0 < b := by linarith [hb.1]
    have e1 : second (fun r : ℤ => |(r : ℝ)| ^ p) n = p * ((p - 1) * b ^ (p - 2)) := by
      rw [eb, add_sub_cancel_left, div_one, ea]
      unfold second
      push_cast
      rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ n), abs_of_nonneg (by linarith : (0 : ℝ) ≤ (n : ℝ) + 1),
        abs_of_nonneg (by linarith : (0 : ℝ) ≤ (n : ℝ) - 1)]
      rw [show (n : ℝ) - (n - 1) = 1 by ring, div_one, sub_add_cancel]; ring
    rw [e1, abs_mul, abs_mul, abs_of_pos hp, abs_of_pos (Real.rpow_pos_of_pos hb0 _), hK₁, mul_assoc, mul_assoc]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)) hp.le
    have hb1 : b ≤ 1 + n := by linarith [hb.2, ha.2]
    have hb2 : 1 + n ≤ 3 * b := by linarith [hb.1, ha.1]
    have h3 : (1 : ℝ) ≤ 3 ^ |p - 2| := Real.one_le_rpow (by norm_num) (abs_nonneg _)
    rcases le_total 0 (p - 2) with h | h
    · refine (Real.rpow_le_rpow hb0.le hb1 h).trans ?_
      exact le_mul_of_one_le_left (by positivity) h3
    · have h4 := Real.rpow_le_rpow_of_nonpos (by positivity : (0 : ℝ) < 1 + n) hb2 h
      rw [Real.mul_rpow (by norm_num) hb0.le] at h4
      have h5 : (3 : ℝ) ^ |p - 2| * 3 ^ (p - 2) = 1 := by
        rw [abs_of_nonpos h, ← Real.rpow_add (by norm_num), neg_add_cancel, Real.rpow_zero]
      calc b ^ (p - 2) = 3 ^ |p - 2| * (3 ^ (p - 2) * b ^ (p - 2)) := by rw [← mul_assoc, h5, one_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_left h4 (by positivity)
  have hev : ∀ r : ℤ, second (fun r : ℤ => |(r : ℝ)| ^ p) r = second (fun r : ℤ => |(r : ℝ)| ^ p) (r.natAbs : ℤ) :=
    fun r => by
    rcases Int.natAbs_eq r with h | h
    · rw [← h]
    · obtain ⟨m, hm⟩ : ∃ m : ℤ, m = (r.natAbs : ℤ) := ⟨_, rfl⟩
      rw [← hm] at h ⊢
      rw [h]; unfold second
      push_cast
      rw [abs_neg, show -(m : ℝ) + 1 = -((m : ℝ) - 1) by ring, show -(m : ℝ) - 1 = -((m : ℝ) + 1) by ring, abs_neg,
        abs_neg]
      ring
  refine ⟨K₁ + K₂, fun r => ?_⟩
  obtain ⟨n, hn⟩ : ∃ n, n = r.natAbs := ⟨_, rfl⟩
  have hrn : |(r : ℝ)| = n := by rw [hn, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  rw [hev r, ← hn, hrn, add_mul]
  by_cases h2 : 2 ≤ n
  · have := hpos n h2
    have h3 : 0 ≤ K₂ * (1 + (n : ℝ)) ^ (p - 2) := by positivity
    linarith
  · -- `|r| ≤ 1`
    have hn1 : (n : ℝ) ≤ 1 := by exact_mod_cast (by omega : n ≤ 1)
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hv : ∀ x : ℝ, |x| ≤ 2 → |x| ^ p ≤ 2 ^ p := fun x hx => Real.rpow_le_rpow (abs_nonneg _) hx hp.le
    have v0 := hv n (by rw [abs_of_nonneg hn0]; linarith)
    have v1 := hv ((n : ℝ) + 1) (by rw [abs_of_nonneg (by linarith)]; linarith)
    have v2 := hv ((n : ℝ) - 1) (by rw [abs_le]; constructor <;> linarith)
    have w0 : 0 ≤ |(n : ℝ)| ^ p := by positivity
    have w1 : 0 ≤ |(n : ℝ) + 1| ^ p := by positivity
    have w2 : 0 ≤ |(n : ℝ) - 1| ^ p := by positivity
    have h3 : |second (fun r : ℤ => |(r : ℝ)| ^ p) (n : ℤ)| ≤ 4 * 2 ^ p := by
      unfold second; push_cast
      rw [abs_le]; constructor <;> linarith
    have h4 : (1 : ℝ) ≤ 4 * (1 + (n : ℝ)) ^ (p - 2) := by
      have h5 : (1 + (n : ℝ)) ^ (-2 : ℝ) ≤ (1 + (n : ℝ)) ^ (p - 2) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      have h6 : (1 / 4 : ℝ) ≤ (1 + (n : ℝ)) ^ (-2 : ℝ) := by
        rw [Real.rpow_neg (by linarith), one_div]
        refine inv_anti₀ (by positivity) ?_
        rw [Real.rpow_two]; nlinarith
      linarith
    have h5 : 4 * 2 ^ p ≤ K₂ * (1 + (n : ℝ)) ^ (p - 2) := by
      rw [hK₂, mul_assoc]
      exact le_mul_of_one_le_right (by positivity) h4
    have h6 : 0 ≤ K₁ * (1 + (n : ℝ)) ^ (p - 2) := by positivity
    linarith

/-! ### The limit -/

variable {d : ℕ} [NeZero d]

/-- **Spatial moments** (thm:singlet-spectral (i)). For `d ≥ 3`, every Noether charge and every `p > 0`,
`X_p(t)/|t|^{p/2} → E|√(2𝒟) G|^p` as `|t| → ∞`, where `X_p(t) = Σ_x |x|^p c_t(x)`. -/
theorem singlet_spatial_moment (hd : 3 ≤ d) {J X : Matrix (Fin d) (Fin d) ℂ} (hX : IsCharge J X) {p : ℝ}
    (hp : 0 < p) :
    Tendsto (fun t => (∑' x : ℤ, |(x : ℝ)| ^ p * (sBond J).ct X t x) / |t| ^ (p / 2)) (cocompact ℝ)
      (𝓝 ((2 * diffCoef hd) ^ (p / 2) * ∫ x, |x| ^ p ∂(gaussianReal 0 1))) := by
  have hv : 0 < vel d := by have := vel_ge_third hd; linarith
  have hd0 : 0 < d := by omega
  obtain ⟨p', hp'⟩ : ∃ p', p' = max (p - 1) (p / 2) := ⟨_, rfl⟩
  have hp'0 : 0 < p' := by rw [hp']; exact lt_of_lt_of_le (by positivity) (le_max_right _ _)
  have hp'p : p' < p := by rw [hp']; exact max_lt (by linarith) (by linarith)
  obtain ⟨A, hA⟩ := profN_bounds (d := d) hd
  have hdep := fun {s : ℝ} (hs : 0 < s) => tendsto_depth_moment hd (profN d) (hA.mono fun t ht => ht.1) hs
  have hY : ∀ {s : ℝ} (t : ℝ), pairAvg (d := d) (L := 2 * profN d t) t (fun w w' => |depY (profN d t) w w'| ^ s) =
      (vel d)⁻¹ ^ s * pairAvg (d := d) (L := 2 * profN d t) t
        (fun w w' => |(dep w' (profN d t) : ℝ) - dep w (profN d t)| ^ s) := fun {s} t => by
    rw [← pairAvg_mul_left]; congr 1; funext w w'
    unfold depY
    rw [abs_div, abs_of_pos hv, div_eq_inv_mul, Real.mul_rpow (by positivity) (abs_nonneg _)]
  -- the main term
  have hmain : Tendsto (fun t => pairAvg (d := d) (L := 2 * profN d t) t
      (fun w w' => |depY (profN d t) w w'| ^ p) / t ^ (p / 2)) atTop
      (𝓝 ((2 * diffCoef hd) ^ (p / 2) * ∫ x, |x| ^ p ∂(gaussianReal 0 1))) := by
    have h := (hdep hp).const_mul ((vel d)⁻¹ ^ p)
    have e : (vel d)⁻¹ ^ p * (dB hd ^ (p / 2) * ∫ x, |x| ^ p ∂(gaussianReal 0 1)) =
        (2 * diffCoef hd) ^ (p / 2) * ∫ x, |x| ^ p ∂(gaussianReal 0 1) := by
      rw [← mul_assoc]
      congr 1
      rw [diffCoef, show 2 * (dB hd / (2 * vel d ^ 2)) = (vel d)⁻¹ ^ 2 * dB hd by field_simp,
        Real.mul_rpow (by positivity) (dB_nonneg hd), ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      congr 2; push_cast; ring
    rw [e] at h
    refine h.congr fun t => ?_
    rw [hY]; ring
  -- the interpolation
  have hint : Tendsto (fun t => pairAvg (d := d) (L := 2 * profN d t) t
      (fun w w' => interp (fun r : ℤ => |(r : ℝ)| ^ p) (depY (profN d t) w w')) / t ^ (p / 2)) atTop
      (𝓝 ((2 * diffCoef hd) ^ (p / 2) * ∫ x, |x| ^ p ∂(gaussianReal 0 1))) := by
    obtain ⟨K, hK, h⟩ := exists_interp_rpow_le hp
    rw [← hp'] at h
    refine tendsto_of_tendsto_of_dist hmain ?_
    have hz1 : Tendsto (fun t : ℝ => t ^ (-(p / 2))) atTop (𝓝 0) := tendsto_rpow_neg_atTop (by positivity)
    have hz2 : Tendsto (fun t : ℝ => t ^ (-((p - p') / 2))) atTop (𝓝 0) := tendsto_rpow_neg_atTop (by linarith)
    have hz := ((hz1.const_mul K).add (((hdep hp'0).const_mul ((vel d)⁻¹ ^ p')).mul hz2 |>.const_mul K))
    rw [mul_zero, mul_zero, mul_zero, add_zero] at hz
    refine squeeze_zero' (Eventually.of_forall fun t => dist_nonneg) ?_ hz
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have htp : 0 < t ^ (p / 2) := Real.rpow_pos_of_pos ht _
    rw [dist_comm, Real.dist_eq, ← sub_div, abs_div, abs_of_pos htp]
    have h1 := (abs_pairAvg_sub_le t (fun w w' : Config d (2 * profN d t) =>
      interp (fun r : ℤ => |(r : ℝ)| ^ p) (depY (profN d t) w w')) (fun w w' => |depY (profN d t) w w'| ^ p)).trans
      (pairAvg_mono t fun w w' => h (depY (profN d t) w w'))
    rw [pairAvg_mul_left, pairAvg_add, pairAvg_const hd0, hY (s := p')] at h1
    refine (div_le_div_of_nonneg_right h1 htp.le).trans (le_of_eq ?_)
    have e1 : t ^ (-((p - p') / 2)) = t ^ (p' / 2) / t ^ (p / 2) := by
      rw [← Real.rpow_sub ht]; congr 1; ring
    have e2 : t ^ (p' / 2) ≠ 0 := (Real.rpow_pos_of_pos ht _).ne'
    rw [e1, Real.rpow_neg ht.le]
    field_simp
  -- the comparison
  have key : Tendsto (fun t => (∑' x : ℤ, |(x : ℝ)| ^ p * (sBond J).ct X t x) / t ^ (p / 2)) atTop
      (𝓝 ((2 * diffCoef hd) ^ (p / 2) * ∫ x, |x| ^ p ∂(gaussianReal 0 1))) := by
    obtain ⟨K, hK⟩ := exists_second_rpow_le hp
    obtain ⟨C, hC, h⟩ := exists_sum_compare (d := d) hd (p - 2)
    obtain ⟨N, hN⟩ := exists_nat_ge p
    have hgrow : ∀ r : ℤ, |(|(r : ℝ)| ^ p)| ≤ 1 * (1 + |(r : ℝ)|) ^ N := fun r => by
      rw [abs_of_nonneg (by positivity), one_mul, ← Real.rpow_natCast]
      exact (Real.rpow_le_rpow (abs_nonneg _) (by linarith) hp.le).trans
        (Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg (r : ℝ)]) hN)
    refine tendsto_of_tendsto_of_dist hint ?_
    obtain ⟨y, hy⟩ : ∃ y, y = max (p - 2 + 15 / 8) 0 := ⟨_, rfl⟩
    have hyp : y < p := by rw [hy]; exact max_lt (by linarith) hp
    have hz : Tendsto (fun t : ℝ => C * K * t ^ (-((p - y) / 2))) atTop (𝓝 0) := by
      have := (tendsto_rpow_neg_atTop (show 0 < (p - y) / 2 by linarith)).const_mul (C * K)
      rwa [mul_zero] at this
    refine squeeze_zero' (Eventually.of_forall fun t => dist_nonneg) ?_ hz
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht1
    have ht : 0 < t := by linarith
    have htp : 0 < t ^ (p / 2) := Real.rpow_pos_of_pos ht _
    have h1 := (h hX hK hgrow t ht1).2
    rw [← hy] at h1
    rw [dist_comm, Real.dist_eq, ← sub_div, abs_div, abs_of_pos htp]
    refine (div_le_div_of_nonneg_right h1 htp.le).trans (le_of_eq ?_)
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul ht.le, mul_div_assoc, ← Real.rpow_sub ht]
    congr 2; ring
  refine (key.comp tendsto_norm_cocompact_atTop).congr fun t => ?_
  simp only [Function.comp_apply, Real.norm_eq_abs]
  rcases abs_choice t with h | h
  · rw [h]
  · rw [h]
    simp only [hX.ct_neg]

end Kpz.Singlet
