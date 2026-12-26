import Kpz.Graded.Row
import Kpz.ZeroMomentum.GrowingRows
import Kpz.Transport.BondCurrent

/-!
# Transport of even charges and relative population in the graded chain

Let `q ≠ 0` be a Hermitian traceless matrix on the even colours, and let `X₂(t) = Σ_x x² c_t(x)`.

* `clipped_lower`: `∫ dI_k/max(v,|ω|) ≥ c/max(v^{1/3}, D_k^{1/2})` for small `v` and `D_k`.
* `first_moment_lower`: `∫ |ω| dS_k ≥ c D_k^{3/2}` for small `D_k`.
* `average_lower`: `∫_0^T X₂(t) t⁻² dt ≥ c T^{1/3}` for large `T`.
* `second_moment_frequently`: `X₂(t) ≥ c t^{4/3}` for arbitrarily large `t`.
-/

noncomputable section

open Matrix MeasureTheory Set Filter Topology Kpz.Rows Kpz.Setting Kpz.ZeroMomentum Kpz.Transport

namespace Kpz.Graded

variable {d : ℕ} {odd : Fin d → Prop} [DecidablePred odd] [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ}

/-- **The clipped inverse frequency** (un:thm:super). -/
theorem clipped_lower (hq : OnEven odd q) (hH : qᴴ = q) (h0 : trace q = 0) (hne : q ≠ 0) :
    ∃ c > 0, ∃ δ > 0, ∀ v k : ℝ, 0 < v → v ≤ δ → Dk k ≤ δ →
      c / max (v ^ ((1 : ℝ) / 3)) (Real.sqrt (Dk k)) ≤ clippedCurrent ((bond odd).Ik q k) v := by
  obtain ⟨a, C, g, ha, hC, hg, hrow⟩ := growing_rows hq hH h0 hne
  obtain ⟨ε, hε, hclip⟩ := clipped_of_growing ha hC
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = min 1 (Real.sqrt g) := ⟨_, rfl⟩
  have hκ0 : 0 < κ := by rw [hκ]; exact lt_min one_pos (Real.sqrt_pos.2 hg)
  have hκ1 : κ ≤ 1 := by rw [hκ]; exact min_le_left _ _
  have hκ2 : κ ^ 2 ≤ g := by
    rw [← Real.sq_sqrt hg.le]
    exact pow_le_pow_left₀ hκ0.le (by rw [hκ]; exact min_le_right _ _) 2
  obtain ⟨δ, hδ, hsize⟩ := exists_size hκ0 (2 * d)
  refine ⟨ε * (κ / 2), by positivity, δ, hδ, fun v k hv hv1 hk => ?_⟩
  obtain ⟨s, hs1, hs2, hs3, hs4⟩ := hsize v (Dk k) hv hv1 (Dk_nonneg k) hk
  have h1 := hclip ((bond odd).Ik q k) s v hv (hs2.trans (pow_le_one₀ hκ0.le hκ1))
    ((hrow s k hs1 (hs3.trans hκ2)).1 v hv)
  refine le_trans ?_ h1
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left hs4 hε.le

/-- **The first moment** (un:thm:super). -/
theorem first_moment_lower (hq : OnEven odd q) (hH : qᴴ = q) (h0 : trace q = 0) (hne : q ≠ 0) :
    ∃ c > 0, ∃ δ > 0, ∀ k : ℝ, Dk k ≤ δ → c * Dk k ^ ((3 : ℝ) / 2) ≤ ∫ ω, |ω| ∂((bond odd).Sk q k) := by
  obtain ⟨a, C, g, ha, hC, hg, hrow⟩ := growing_rows hq hH h0 hne
  obtain ⟨δ, hδ, hsize⟩ := exists_size (Real.sqrt_pos.2 hg) (2 * d)
  refine ⟨a * (Real.sqrt g / 2), by positivity, δ, hδ, fun k hk => ?_⟩
  rcases (Dk_nonneg k).eq_or_lt with h | hD
  · rw [← h, Real.zero_rpow (by norm_num), mul_zero]
    exact integral_nonneg fun ω => abs_nonneg ω
  · obtain ⟨r, hr⟩ : ∃ r, r = Real.sqrt (Dk k) := ⟨_, rfl⟩
    have hr0 : 0 < r := by rw [hr]; exact Real.sqrt_pos.2 hD
    have hr2 : r ^ 2 = Dk k := by rw [hr]; exact Real.sq_sqrt hD.le
    obtain ⟨v, hv⟩ : ∃ v, v = min δ (r ^ 3) := ⟨_, rfl⟩
    have hv0 : 0 < v := by rw [hv]; positivity
    obtain ⟨s, hs1, -, hs3, hs4⟩ := hsize v (Dk k) hv0 (hv ▸ min_le_left _ _) (Dk_nonneg k) hk
    rw [Real.sq_sqrt hg.le] at hs3
    have h1 := (hrow s k hs1 hs3).2
    refine le_trans ?_ h1
    have h2 : v ^ ((1 : ℝ) / 3) ≤ r := by
      calc v ^ ((1 : ℝ) / 3) ≤ (r ^ 3) ^ ((1 : ℝ) / 3) := by
            gcongr; rw [hv]; exact min_le_right _ _
        _ = r := by rw [← Real.rpow_natCast, ← Real.rpow_mul hr0.le]; norm_num
    rw [← hr, max_eq_right h2] at hs4
    have h3 : Dk k ^ ((3 : ℝ) / 2) = r ^ 3 := by
      rw [hr, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hD.le]; norm_num
    rw [h3, ← hr2]
    calc a * (Real.sqrt g / 2) * r ^ 3 = a * (Real.sqrt g / 2 / r) * (r ^ 2) ^ 2 := by field_simp
      _ ≤ a * s * (r ^ 2) ^ 2 := by gcongr

/-- `X₂(t) = ∫ κ_t dI_0`. -/
lemma second_moment_kernel (hq : OnEven odd q) (hH : qᴴ = q) (h0 : trace q = 0) (hne : q ≠ 0) (t : ℝ) :
    ∑' x : ℤ, (x : ℝ) ^ 2 * (bond odd).ct q t x = ∫ ω, kernT t ω ∂((bond odd).Ik q 0) :=
  (bond odd).second_moment_eq (bond_conserves hq.block) hH hne h0 (iota_pos hq hH hne h0) t

/-- **The time average** (un:thm:super). -/
theorem average_lower (hq : OnEven odd q) (hH : qᴴ = q) (h0 : trace q = 0) (hne : q ≠ 0) :
    ∃ c > 0, ∀ᶠ T : ℝ in atTop, c * T ^ ((1 : ℝ) / 3) ≤
      ∫ t in Ioc 0 T, (∑' x : ℤ, (x : ℝ) ^ 2 * (bond odd).ct q t x) / t ^ 2 := by
  obtain ⟨c, hc, δ, hδ, h⟩ := clipped_lower hq hH h0 hne
  refine ⟨11 / 12 * c, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop δ⁻¹, eventually_gt_atTop 0] with T hT hT0
  have hD : Dk 0 = 0 := by unfold Dk; simp
  have h1 := h T⁻¹ 0 (inv_pos.2 hT0) (inv_le_of_inv_le₀ hδ hT) (by rw [hD]; exact hδ.le)
  have h2 : (0 : ℝ) < T ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hT0 _
  rw [hD, Real.sqrt_zero, Real.inv_rpow hT0.le, max_eq_left (inv_pos.2 h2).le, div_inv_eq_mul] at h1
  simp only [second_moment_kernel hq hH h0 hne]
  refine le_trans ?_ (kernel_average _ hT0)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left h1 (by norm_num)

/-- **Large values of the second moment** (un:thm:super). -/
theorem second_moment_frequently (hq : OnEven odd q) (hH : qᴴ = q) (h0 : trace q = 0) (hne : q ≠ 0) :
    ∃ c > 0, ∃ᶠ t : ℝ in atTop, c * t ^ ((4 : ℝ) / 3) ≤ ∑' x : ℤ, (x : ℝ) ^ 2 * (bond odd).ct q t x := by
  obtain ⟨c, hc, h⟩ := average_lower hq hH h0 hne
  refine ⟨c / 6, by positivity, ?_⟩
  refine frequently_of_average (M := ((bond odd).Ik q 0 univ).toReal) hc (fun t => ?_) (fun t => ?_) h
  · rw [second_moment_kernel hq hH h0 hne]
    refine (integral_mono_of_nonneg (ae_of_all _ (kernT_nonneg t)) (integrable_const (t ^ 2))
      (ae_of_all _ (kernT_le t))).trans (le_of_eq ?_)
    rw [integral_const, smul_eq_mul]; rfl
  · rw [second_moment_kernel hq hH h0 hne]
    exact integral_nonneg (kernT_nonneg t)

/-! ### Relative population -/

/-- The two colour blocks have opposite signs. Subtracting the mean centres their difference. -/
def population (odd : Fin d → Prop) [DecidablePred odd] : Matrix (Fin d) (Fin d) ℂ :=
  let F : Matrix (Fin d) (Fin d) ℂ := diagonal fun a => sg odd a a
  F - (trace F / (d : ℂ)) • 1

lemma population_charge {a b : Fin d} (ha : ¬odd a) (hb : odd b) :
    Block odd (population odd) ∧ (population odd)ᴴ = population odd ∧
      population odd ≠ 0 ∧ trace (population odd) = 0 := by
  let F : Matrix (Fin d) (Fin d) ℂ := diagonal fun i => sg odd i i
  have hF : Fᴴ = F := by
    ext i j
    by_cases h : i = j
    · subst j
      simp [F, sg_star]
    · simp [F, h, Ne.symm h]
  have ht : star (trace F) = trace F := by rw [← trace_conjTranspose, hF]
  unfold population
  change Block odd (F - _ • 1) ∧ _
  refine ⟨fun i j hij => ?_, ?_, ?_, ?_⟩
  · by_cases h : i = j
    · rw [h]
    · exact False.elim (hij (by simp [F, h]))
  · change (F - (trace F / (d : ℂ)) • 1)ᴴ = _
    rw [conjTranspose_sub, hF, conjTranspose_smul, conjTranspose_one, star_div₀, ht, star_natCast]
  · intro h
    change F - (trace F / (d : ℂ)) • 1 = 0 at h
    have h₁ := congrFun (congrFun h a) a
    have h₂ := congrFun (congrFun h b) b
    simp only [F, Matrix.sub_apply, Matrix.smul_apply, one_apply_eq, smul_eq_mul, mul_one, diagonal_apply_eq] at h₁ h₂
    have he := h₁.trans h₂.symm
    norm_num [sg, ha, hb] at he
  · rw [trace_sub, trace_smul, trace_one, Fintype.card_fin, smul_eq_mul,
      div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne d)), sub_self]

/-- For a chain with both parities, the ballistic coefficient of the relative population
is exactly the mass of the current at frequency zero. -/
theorem population_limit {a b : Fin d} (ha : ¬odd a) (hb : odd b) :
    Tendsto (fun t : ℝ => (∑' x : ℤ, (x : ℝ) ^ 2 * (bond odd).ct (population odd) t x) / t ^ 2)
      atTop (𝓝 (((bond odd).Ik (population odd) 0).real {0})) := by
  obtain ⟨hq, hH, hne, h0⟩ := population_charge ha hb
  simp only [(bond odd).second_moment_eq (bond_conserves hq) hH hne h0 (iota_pos_of_trace odd hH hne h0)]
  exact ballistic_limit _

end Kpz.Graded
