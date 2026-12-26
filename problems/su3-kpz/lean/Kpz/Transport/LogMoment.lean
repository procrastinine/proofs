import Kpz.Transport.LogAverageKernel

/-!
# A logarithmic time integral

If a departure `Δ(t) = 1 - C(k, t)` behaves like `D² 𝒟 t` for `1 ≪ t ≪ 1/D²` and is at most `2` later, then
`∫_0^∞ Δ(t)/t² dt` is close to `D² 𝒟 log(1/D²)` for small `D` (`tendsto_log_moment`). This is the logarithm in the
first absolute frequency moment of a diffusing charge wave.
-/

noncomputable section

open Filter Topology MeasureTheory Set

namespace Kpz.Transport

/-- One value of `D`: the time integral of `Δ(t)/t²` for a departure with `|Δ - D² 𝒟 t| ≤ D²(ε t + C D² t²)`
after the time `T₀`. -/
lemma abs_log_integral_sub_le {Δ : ℝ → ℝ} {D 𝒟 A C ε T₀ : ℝ} (hD : 0 < D) (hT₀ : 1 ≤ T₀)
    (hT : T₀ ≤ (D ^ 2)⁻¹) (h𝒟 : 0 ≤ 𝒟) (hA : 0 ≤ A) (hC : 0 ≤ C) (hε : 0 ≤ ε)
    (hi : IntegrableOn (fun t => Δ t * (t ^ 2)⁻¹) (Ioi 0)) (h0 : ∀ t, 0 ≤ Δ t) (h2 : ∀ t, Δ t ≤ 2)
    (h1 : ∀ t, Δ t ≤ D ^ 2 * (A * t ^ 2))
    (h : ∀ t, T₀ ≤ t → |Δ t - D ^ 2 * (𝒟 * t)| ≤ D ^ 2 * (ε * t + C * (D ^ 2 * t ^ 2))) :
    |(∫ t in Ioi 0, Δ t * (t ^ 2)⁻¹) - D ^ 2 * (𝒟 * (2 * Real.log (1 / D)))| ≤
      D ^ 2 * (A * T₀ + 2 + C + 𝒟 * Real.log T₀ + ε * (2 * Real.log (1 / D))) := by
  obtain ⟨T, hTd⟩ : ∃ T, T = (D ^ 2)⁻¹ := ⟨_, rfl⟩
  rw [← hTd] at hT
  have hT0 : 0 < T₀ := by linarith
  have hTp : 0 < T := by linarith
  have hDT : D ^ 2 * T = 1 := by rw [hTd]; field_simp
  have hlogT : Real.log T = 2 * Real.log (1 / D) := by
    rw [hTd, Real.log_inv, Real.log_pow, one_div, Real.log_inv]; push_cast; ring
  have hlog0 : 0 ≤ Real.log T₀ := Real.log_nonneg hT₀
  have hlogle : Real.log T₀ ≤ Real.log T := Real.log_le_log hT0 hT
  -- the three parts
  have s1 : Ioi (0 : ℝ) = Ioc 0 T₀ ∪ Ioi T₀ := (Ioc_union_Ioi_eq_Ioi hT0.le).symm
  have s2 : Ioi T₀ = Ioc T₀ T ∪ Ioi T := (Ioc_union_Ioi_eq_Ioi hT).symm
  have i1 : IntegrableOn (fun t => Δ t * (t ^ 2)⁻¹) (Ioc 0 T₀) := hi.mono_set fun t ht => ht.1
  have i23 : IntegrableOn (fun t => Δ t * (t ^ 2)⁻¹) (Ioi T₀) := hi.mono_set fun t ht => hT0.trans ht
  have i2 : IntegrableOn (fun t => Δ t * (t ^ 2)⁻¹) (Ioc T₀ T) := i23.mono_set fun t ht => ht.1
  have i3 : IntegrableOn (fun t => Δ t * (t ^ 2)⁻¹) (Ioi T) := i23.mono_set fun t ht => lt_of_le_of_lt hT ht
  have e : ∫ t in Ioi 0, Δ t * (t ^ 2)⁻¹ = (∫ t in Ioc 0 T₀, Δ t * (t ^ 2)⁻¹) +
      ((∫ t in Ioc T₀ T, Δ t * (t ^ 2)⁻¹) + ∫ t in Ioi T, Δ t * (t ^ 2)⁻¹) := by
    rw [s1, setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi i1 i23]
    conv_lhs => rw [s2]
    rw [setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi i2 i3]
  have hnn : ∀ t, 0 ≤ Δ t * (t ^ 2)⁻¹ := fun t => mul_nonneg (h0 t) (by positivity)
  -- early times
  have b1 : ∫ t in Ioc 0 T₀, Δ t * (t ^ 2)⁻¹ ≤ D ^ 2 * (A * T₀) := by
    have h3 := setIntegral_mono_on (g := fun _ => D ^ 2 * A) i1 (integrableOn_const (by simp)) measurableSet_Ioc
      fun t ht => by
        have ht0 : 0 < t := ht.1
        rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
        refine (h1 t).trans (le_of_eq (by ring))
    refine h3.trans (le_of_eq ?_)
    rw [setIntegral_const, measureReal_def, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal hT0.le, smul_eq_mul]
    ring
  have b1' : 0 ≤ ∫ t in Ioc 0 T₀, Δ t * (t ^ 2)⁻¹ := setIntegral_nonneg measurableSet_Ioc fun t _ => hnn t
  -- late times
  have hpow : ∀ t ∈ Ioi T, t ^ (-2 : ℝ) = (t ^ 2)⁻¹ := fun t ht => by
    rw [Real.rpow_neg (hTp.trans ht).le, Real.rpow_two]
  have b3 : ∫ t in Ioi T, Δ t * (t ^ 2)⁻¹ ≤ D ^ 2 * 2 := by
    have i4 : IntegrableOn (fun t : ℝ => 2 * t ^ (-2 : ℝ)) (Ioi T) :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num) hTp).const_mul 2
    have h3 := setIntegral_mono_on i3 i4 measurableSet_Ioi fun t ht => by
      rw [hpow t ht]; exact mul_le_mul_of_nonneg_right (h2 t) (by positivity)
    refine h3.trans (le_of_eq ?_)
    rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num) hTp, show (-2 : ℝ) + 1 = -1 by norm_num,
      Real.rpow_neg_one, hTd]
    field_simp
  have b3' : 0 ≤ ∫ t in Ioi T, Δ t * (t ^ 2)⁻¹ := setIntegral_nonneg measurableSet_Ioi fun t _ => hnn t
  -- the logarithmic range
  have hcont : ContinuousOn (fun t : ℝ => t⁻¹) (Icc T₀ T) :=
    continuousOn_inv₀.mono fun t ht => (hT0.trans_le ht.1).ne'
  have i5 : IntegrableOn (fun t : ℝ => t⁻¹) (Ioc T₀ T) := hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have v5 : ∫ t in Ioc T₀ T, t⁻¹ = Real.log T - Real.log T₀ := by
    rw [← intervalIntegral.integral_of_le hT, integral_inv_of_pos hT0 hTp, Real.log_div hTp.ne' hT0.ne']
  have b2 : |(∫ t in Ioc T₀ T, Δ t * (t ^ 2)⁻¹) - D ^ 2 * 𝒟 * (Real.log T - Real.log T₀)| ≤
      D ^ 2 * (ε * (Real.log T - Real.log T₀) + C) := by
    rw [← v5, ← integral_const_mul, ← integral_sub i2 (i5.const_mul _), ← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    have i6 : IntegrableOn (fun t : ℝ => D ^ 2 * ε * t⁻¹ + D ^ 2 * (C * D ^ 2)) (Ioc T₀ T) :=
      (i5.const_mul _).add (integrableOn_const (by simp))
    have h3 := setIntegral_mono_on (i2.sub (i5.const_mul (D ^ 2 * 𝒟))).norm i6 measurableSet_Ioc fun t ht => by
      have ht0 : 0 < t := hT0.trans ht.1
      have e1 : Δ t * (t ^ 2)⁻¹ - D ^ 2 * 𝒟 * t⁻¹ = (Δ t - D ^ 2 * (𝒟 * t)) * (t ^ 2)⁻¹ := by field_simp
      simp only [Pi.sub_apply]
      rw [Real.norm_eq_abs, e1, abs_mul, abs_of_pos (by positivity : 0 < (t ^ 2)⁻¹), ← div_eq_mul_inv,
        div_le_iff₀ (by positivity)]
      refine (h t ht.1.le).trans (le_of_eq ?_)
      field_simp
    refine h3.trans ?_
    rw [integral_add (i5.const_mul _) (integrableOn_const (by simp)), integral_const_mul, v5, setIntegral_const,
      measureReal_def, Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith), smul_eq_mul]
    have h4 : (T - T₀) * (D ^ 2 * (C * D ^ 2)) = D ^ 2 * (C * (D ^ 2 * T)) - T₀ * (D ^ 2 * (C * D ^ 2)) := by ring
    rw [h4, hDT, mul_one]
    have h5 : 0 ≤ T₀ * (D ^ 2 * (C * D ^ 2)) := by positivity
    linarith [mul_add (D ^ 2) (ε * (Real.log T - Real.log T₀)) C, mul_assoc (D ^ 2) ε (Real.log T - Real.log T₀)]
  rw [e, ← hlogT]
  have c1 : 0 ≤ D ^ 2 * (𝒟 * Real.log T₀) := by positivity
  have c2 : 0 ≤ D ^ 2 * (ε * Real.log T₀) := by positivity
  have c3 : 0 ≤ D ^ 2 * (A * T₀) := by positivity
  have c4 : 0 ≤ D ^ 2 := by positivity
  rw [abs_le] at b2 ⊢
  constructor <;> nlinarith [b2.1, b2.2]

/-- **A logarithmic time integral.** Suppose `D → 0` along a filter, `0 ≤ Δ_k ≤ 2`, `Δ_k(t) ≤ A D² t²`, and for every
`ε > 0` there are `T₀` and `C` with `|Δ_k(t) - D² 𝒟 t| ≤ D²(ε t + C D² t²)` for `t ≥ T₀`. Then
`∫_0^∞ Δ_k(t)/t² dt / (D² log(1/D)) → 2𝒟`. -/
theorem tendsto_log_moment {ι : Type*} {l : Filter ι} {Δ : ι → ℝ → ℝ} {D : ι → ℝ} {𝒟 A : ℝ}
    (hD : Tendsto D l (𝓝[>] 0)) (h𝒟 : 0 ≤ 𝒟) (hA : 0 ≤ A)
    (hi : ∀ k, IntegrableOn (fun t => Δ k t * (t ^ 2)⁻¹) (Ioi 0)) (h0 : ∀ k t, 0 ≤ Δ k t) (h2 : ∀ k t, Δ k t ≤ 2)
    (h1 : ∀ k t, Δ k t ≤ D k ^ 2 * (A * t ^ 2))
    (h : ∀ ε : ℝ, 0 < ε → ∃ T₀ C : ℝ, 1 ≤ T₀ ∧ 0 ≤ C ∧ ∀ᶠ k in l, ∀ t, T₀ ≤ t →
      |Δ k t - D k ^ 2 * (𝒟 * t)| ≤ D k ^ 2 * (ε * t + C * (D k ^ 2 * t ^ 2))) :
    Tendsto (fun k => (∫ t in Ioi 0, Δ k t * (t ^ 2)⁻¹) / (D k ^ 2 * Real.log (1 / D k))) l (𝓝 (2 * 𝒟)) := by
  have hD0 : ∀ᶠ k in l, 0 < D k := hD.eventually self_mem_nhdsWithin
  have hinv : Tendsto (fun k => 1 / D k) l atTop := by
    simp only [one_div]; exact tendsto_inv_nhdsGT_zero.comp hD
  have hL : Tendsto (fun k => Real.log (1 / D k)) l atTop := Real.tendsto_log_atTop.comp hinv
  have hT : Tendsto (fun k => (D k ^ 2)⁻¹) l atTop := by
    have := (tendsto_pow_atTop two_ne_zero).comp hinv
    refine this.congr fun k => ?_
    simp only [Function.comp_apply]; rw [one_div, inv_pow]
  rw [Metric.tendsto_nhds]
  intro η hη
  obtain ⟨T₀, C, hT₀, hC, hev⟩ := h (η / 8) (by positivity)
  obtain ⟨B, hB⟩ : ∃ B, B = A * T₀ + 2 + C + 𝒟 * Real.log T₀ := ⟨_, rfl⟩
  have hB0 : 0 ≤ B := by
    have := Real.log_nonneg hT₀
    rw [hB]; positivity
  filter_upwards [hD0, hev, hT.eventually_ge_atTop T₀, hL.eventually_gt_atTop (4 * B / η), hL.eventually_gt_atTop 0]
    with k hk hk1 hk2 hk3 hk4
  have h3 := abs_log_integral_sub_le hk hT₀ hk2 h𝒟 hA hC (by positivity) (hi k) (h0 k) (h2 k) (h1 k) hk1
  rw [← hB] at h3
  obtain ⟨L, hLd⟩ : ∃ L, L = Real.log (1 / D k) := ⟨_, rfl⟩
  rw [← hLd] at h3 hk3 hk4 ⊢
  have hDL : 0 < D k ^ 2 * L := by positivity
  rw [Real.dist_eq]
  have e : (∫ t in Ioi 0, Δ k t * (t ^ 2)⁻¹) / (D k ^ 2 * L) - 2 * 𝒟 =
      ((∫ t in Ioi 0, Δ k t * (t ^ 2)⁻¹) - D k ^ 2 * (𝒟 * (2 * L))) / (D k ^ 2 * L) := by
    field_simp
  rw [e, abs_div, abs_of_pos hDL, div_lt_iff₀ hDL]
  refine h3.trans_lt ?_
  rw [div_lt_iff₀ hη] at hk3
  have h4 : B + η / 8 * (2 * L) < η * L := by nlinarith
  calc D k ^ 2 * (B + η / 8 * (2 * L)) < D k ^ 2 * (η * L) := mul_lt_mul_of_pos_left h4 (by positivity)
    _ = η * (D k ^ 2 * L) := by ring

end Kpz.Transport
