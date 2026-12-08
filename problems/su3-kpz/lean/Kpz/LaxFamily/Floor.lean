import Kpz.LaxFamily.FloorDefs

/-!
# The floor constant of a two-eigenvalue Lax family: proof

`lfFloorLower : LfFloorLower` (eq:lf-floor; the computation in the proof of thm:lax-family). With
`a = (2κ/(3σ²))^{1/2}`, `δ = √D`, `s = ⌊a/δ⌋` and `u = θs`, `θ = σ/√2` (so `x = sδ ∈ (a-δ, a]`):

* `W D ≤ κ + Caδ` for `W = u² + W_s` (by (R8) and `(3σ²/2)a² = κ`);
* `κ² + W(W-κ)D² = (WD - κD/2)² + κ²(1 - D²/4) ∈ (0, 2(κ + Caδ)²]` (for `D ≤ 1`);
* `2|u|κγ_s D² ≥ √2σκ(Γx³δ - Cx²δ²)` (by (R8));

so the right side is at least `σκ(Γx³δ³ - Cx²δ⁴)/(κ + Caδ)² ≥ bδ³ - C'δ⁴` with
`b = σΓa³/κ = (2/3)^{3/2}Γ√κ/σ²`.
-/

noncomputable section

namespace Kpz.LaxFamily

/-- The first two steps of the computation (proof of thm:lax-family): with `x = Sδ ≤ a`, `u = σS/√2` and
`W = u² + W_s`, one has `W D ≤ κ + Caδ` and `κ² + W(W-κ)D² ≤ 2(κ + Caδ)²` for `D = δ²`, so the right
side of the first inequality of eq:lf-floor is at least `σκ(Γx³δ³ - Cx²δ⁴)/(κ + Caδ)²`. -/
lemma floor_rhs_ge (κ σ Γ C a δ S Ws γs : ℝ) (hκ : 0 < κ) (hσ : 0 < σ) (hC : 0 ≤ C)
    (ha2 : 3 * σ ^ 2 * a ^ 2 = 2 * κ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hS : 1 ≤ S)
    (hx1 : S * δ ≤ a) (hP0 : 0 ≤ Γ * (S * δ) ^ 3 * δ - C * (S * δ) ^ 2 * δ ^ 2) (hW0 : 0 < Ws)
    (hWu : Ws ≤ σ ^ 2 * S ^ 2 + C * S) (hγl : Γ * S ^ 2 - C * S ≤ γs) :
    σ * κ * (Γ * (S * δ) ^ 3 * δ ^ 3 - C * (S * δ) ^ 2 * δ ^ 4) / (κ + C * a * δ) ^ 2
      ≤ lfFloorRHS κ Ws γs (σ / Real.sqrt 2 * S) (δ ^ 2) := by
  have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hs2 : 0 < Real.sqrt 2 := by positivity
  have h2s : 2 * (σ / Real.sqrt 2) = Real.sqrt 2 * σ := by
    rw [mul_div_assoc', div_eq_iff hs2.ne']
    linear_combination (-σ) * h2
  have hu0 : 0 ≤ σ / Real.sqrt 2 * S := by positivity
  have hu2 : (σ / Real.sqrt 2 * S) ^ 2 = σ ^ 2 * S ^ 2 / 2 := by
    rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num)]; ring
  have ha0 : 0 ≤ a := le_trans (by positivity) hx1
  unfold lfFloorRHS
  obtain ⟨W, hW⟩ : ∃ W, W = (σ / Real.sqrt 2 * S) ^ 2 + Ws := ⟨_, rfl⟩
  rw [← hW]
  have hW0' : 0 < W := by rw [hW]; positivity
  -- `W D ≤ κ + Caδ`
  have hw : W * δ ^ 2 ≤ κ + C * a * δ := by
    have e : W * δ ^ 2 = σ ^ 2 * S ^ 2 * δ ^ 2 / 2 + Ws * δ ^ 2 := by rw [hW, hu2]; ring
    have h3 := mul_le_mul_of_nonneg_right hWu (sq_nonneg δ)
    have hxx : (S * δ) ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ (by positivity) hx1 2
    have h4 := mul_le_mul_of_nonneg_left hxx (show 0 ≤ 3 * σ ^ 2 / 2 by positivity)
    have h5 := mul_le_mul_of_nonneg_left hx1 (show 0 ≤ C * δ by positivity)
    nlinarith
  have hw0 : 0 ≤ W * δ ^ 2 := by positivity
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = κ ^ 2 + W * (W - κ) * (δ ^ 2) ^ 2 := ⟨_, rfl⟩
  rw [← hQ]
  have hQ0 : 0 < Q := by
    have e : Q = (W * δ ^ 2 - κ * δ ^ 2 / 2) ^ 2 + κ ^ 2 * (1 - (δ ^ 2) ^ 2 / 4) := by
      rw [hQ]; ring
    have h1 : (δ ^ 2) ^ 2 ≤ 1 := pow_le_one₀ (by positivity) (pow_le_one₀ hδ.le hδ1)
    have h1' : 0 < κ ^ 2 * (1 - (δ ^ 2) ^ 2 / 4) := mul_pos (by positivity) (by linarith)
    rw [e]; positivity
  have hQle : Q ≤ 2 * (κ + C * a * δ) ^ 2 := by
    have e : Q = κ ^ 2 + (W * δ ^ 2) ^ 2 - κ * (W * δ ^ 2) * δ ^ 2 := by rw [hQ]; ring
    have h4 : 0 ≤ κ * (W * δ ^ 2) * δ ^ 2 := by positivity
    have h5 : (W * δ ^ 2) ^ 2 ≤ (κ + C * a * δ) ^ 2 := pow_le_pow_left₀ hw0 hw 2
    have h6 : κ ^ 2 ≤ (κ + C * a * δ) ^ 2 :=
      pow_le_pow_left₀ hκ.le (le_add_of_nonneg_right (by positivity)) 2
    rw [e]; linarith
  have hsq : Real.sqrt Q ≤ Real.sqrt 2 * (κ + C * a * δ) := by
    have : 0 ≤ κ + C * a * δ := by positivity
    rw [show Real.sqrt 2 * (κ + C * a * δ) = Real.sqrt (2 * (κ + C * a * δ) ^ 2) by
      rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq this]]
    exact Real.sqrt_le_sqrt hQle
  have hden0 : 0 < W * Real.sqrt Q := mul_pos hW0' (Real.sqrt_pos.mpr hQ0)
  have hden : W * Real.sqrt Q ≤ Real.sqrt 2 * (κ + C * a * δ) ^ 2 / δ ^ 2 := by
    have hW' : W ≤ (κ + C * a * δ) / δ ^ 2 := by rw [le_div_iff₀ (by positivity)]; exact hw
    calc W * Real.sqrt Q ≤ ((κ + C * a * δ) / δ ^ 2) * (Real.sqrt 2 * (κ + C * a * δ)) :=
          mul_le_mul hW' hsq (Real.sqrt_nonneg _) (by positivity)
      _ = _ := by ring
  -- the numerator
  have hnum : Real.sqrt 2 * σ * κ * (Γ * (S * δ) ^ 3 * δ - C * (S * δ) ^ 2 * δ ^ 2)
      ≤ 2 * |σ / Real.sqrt 2 * S| * κ * γs * (δ ^ 2) ^ 2 := by
    rw [abs_of_nonneg hu0]
    have e1 : 2 * (σ / Real.sqrt 2 * S) * κ * γs * (δ ^ 2) ^ 2
        = Real.sqrt 2 * σ * κ * δ ^ 4 * (S * γs) := by
      rw [show 2 * (σ / Real.sqrt 2 * S) = 2 * (σ / Real.sqrt 2) * S by ring, h2s]; ring
    have e2 : Real.sqrt 2 * σ * κ * (Γ * (S * δ) ^ 3 * δ - C * (S * δ) ^ 2 * δ ^ 2)
        = Real.sqrt 2 * σ * κ * δ ^ 4 * (S * (Γ * S ^ 2 - C * S)) := by ring
    rw [e1, e2]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hγl (by linarith)) (by positivity)
  have e : σ * κ * (Γ * (S * δ) ^ 3 * δ ^ 3 - C * (S * δ) ^ 2 * δ ^ 4) / (κ + C * a * δ) ^ 2
      = Real.sqrt 2 * σ * κ * (Γ * (S * δ) ^ 3 * δ - C * (S * δ) ^ 2 * δ ^ 2)
          / (Real.sqrt 2 * (κ + C * a * δ) ^ 2 / δ ^ 2) := by
    have : 0 < κ + C * a * δ := by positivity
    field_simp
  rw [e]
  calc Real.sqrt 2 * σ * κ * (Γ * (S * δ) ^ 3 * δ - C * (S * δ) ^ 2 * δ ^ 2)
        / (Real.sqrt 2 * (κ + C * a * δ) ^ 2 / δ ^ 2)
      ≤ Real.sqrt 2 * σ * κ * (Γ * (S * δ) ^ 3 * δ - C * (S * δ) ^ 2 * δ ^ 2)
        / (W * Real.sqrt Q) :=
        div_le_div_of_nonneg_left (by positivity) hden0 hden
    _ ≤ _ := div_le_div_of_nonneg_right hnum hden0.le

/-- The last step of the computation (proof of thm:lax-family): for `a - δ ≤ x ≤ a` and `2Caδ ≤ κ`,
`σκ(Γx³δ³ - Cx²δ⁴)/(κ + Caδ)² ≥ bδ³ - C'δ⁴` with `b = σΓa³/κ`. -/
lemma floor_alg (κ σ Γ C a δ x : ℝ) (hκ : 0 < κ) (hσ : 0 < σ) (hΓ : 0 < Γ) (hC : 0 ≤ C)
    (ha : 0 < a) (hδ : 0 < δ) (hx0 : 0 ≤ x) (hx1 : x ≤ a) (hx2 : a - δ ≤ x) (hδa : δ ≤ a)
    (hCx : C * δ ≤ Γ * x) (ht : 2 * C * a * δ ≤ κ) :
    σ * Γ * a ^ 3 / κ * δ ^ 3
        - (σ * ((3 * Γ + C) * a ^ 2) / κ + 2 * C * a * (σ * Γ * a ^ 3 / κ) / κ) * δ ^ 4
      ≤ σ * κ * (Γ * x ^ 3 * δ ^ 3 - C * x ^ 2 * δ ^ 4) / (κ + C * a * δ) ^ 2 := by
  have hε0 : 0 ≤ C * a * δ := by positivity
  have hP0 : 0 ≤ Γ * x ^ 3 * δ ^ 3 - C * x ^ 2 * δ ^ 4 := by
    have e : Γ * x ^ 3 * δ ^ 3 - C * x ^ 2 * δ ^ 4 = x ^ 2 * δ ^ 3 * (Γ * x - C * δ) := by ring
    rw [e]; exact mul_nonneg (by positivity) (by linarith)
  have hx3 : a ^ 3 - 3 * a ^ 2 * δ ≤ x ^ 3 := by
    have h9 : (a - δ) ^ 3 ≤ x ^ 3 := pow_le_pow_left₀ (by linarith) hx2 3
    have e : (a - δ) ^ 3 - (a ^ 3 - 3 * a ^ 2 * δ) = δ ^ 2 * (3 * a - δ) := by ring
    have : 0 ≤ δ ^ 2 * (3 * a - δ) := mul_nonneg (sq_nonneg δ) (by linarith)
    linarith
  have hxx : x ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ hx0 hx1 2
  obtain ⟨P, hP⟩ : ∃ P, P = Γ * x ^ 3 * δ ^ 3 - C * x ^ 2 * δ ^ 4 := ⟨_, rfl⟩
  obtain ⟨Pl, hPl⟩ : ∃ Pl, Pl = Γ * a ^ 3 * δ ^ 3 - (3 * Γ + C) * a ^ 2 * δ ^ 4 := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G, G = Γ * a ^ 3 * δ ^ 3 := ⟨_, rfl⟩
  obtain ⟨t, htd⟩ : ∃ t, t = 2 * (C * a * δ) / κ := ⟨_, rfl⟩
  rw [← hP]
  rw [← hP] at hP0
  have hPlP : Pl ≤ P := by
    have h1 := mul_le_mul_of_nonneg_left hx3 (show 0 ≤ Γ * δ ^ 3 by positivity)
    have h2 := mul_le_mul_of_nonneg_left hxx (show 0 ≤ C * δ ^ 4 by positivity)
    rw [hPl, hP]; nlinarith
  have hPlG : Pl ≤ G := by
    have : 0 ≤ (3 * Γ + C) * a ^ 2 * δ ^ 4 := by positivity
    rw [hPl, hG]; linarith
  have ht0 : 0 ≤ t := by rw [htd]; positivity
  have ht1 : 0 ≤ 1 - t := by
    rw [htd, sub_nonneg, div_le_one hκ]; linarith
  have hinv : (1 - t) * (κ + C * a * δ) ^ 2 ≤ κ ^ 2 := by
    have e : (1 - t) * (κ + C * a * δ) ^ 2
        = κ ^ 2 - (3 * κ * (C * a * δ) ^ 2 + 2 * (C * a * δ) ^ 3) / κ := by
      rw [htd]; field_simp; ring
    have : 0 ≤ (3 * κ * (C * a * δ) ^ 2 + 2 * (C * a * δ) ^ 3) / κ := by positivity
    rw [e]; linarith
  have e : σ * Γ * a ^ 3 / κ * δ ^ 3
        - (σ * ((3 * Γ + C) * a ^ 2) / κ + 2 * C * a * (σ * Γ * a ^ 3 / κ) / κ) * δ ^ 4
      = σ / κ * (Pl - t * G) := by
    rw [hPl, htd, hG]; field_simp; ring
  rw [e]
  have h1 : Pl - t * G ≤ P * (1 - t) := by
    have := mul_le_mul_of_nonneg_left hPlG ht0
    have := mul_le_mul_of_nonneg_right hPlP ht1
    nlinarith
  have h3 : σ / κ * (P * (1 - t)) ≤ σ * κ * P / (κ + C * a * δ) ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    calc σ / κ * (P * (1 - t)) * (κ + C * a * δ) ^ 2
        = σ * P / κ * ((1 - t) * (κ + C * a * δ) ^ 2) := by ring
      _ ≤ σ * P / κ * κ ^ 2 := mul_le_mul_of_nonneg_left hinv (by positivity)
      _ = σ * κ * P := by field_simp
  exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans h3

/-- **eq:lf-floor, second inequality from the first** (proof of thm:lax-family). -/
theorem lfFloorLower : LfFloorLower := by
  intro κ σ Γ C W γ hκ hσ hΓ hR
  have hC : 0 ≤ C := by
    have h := (hR 1 le_rfl).2.1
    have := abs_nonneg (W 1 - σ ^ 2 * ((1 : ℕ) : ℝ) ^ 2)
    push_cast at h this
    linarith
  obtain ⟨r, hr⟩ : ∃ r, r = Real.sqrt (2 / 3) := ⟨_, rfl⟩
  have hr0 : 0 < r := by rw [hr]; positivity
  have hr2 : r ^ 2 = 2 / 3 := by rw [hr, Real.sq_sqrt (by norm_num)]
  obtain ⟨a, ha⟩ : ∃ a, a = r * Real.sqrt κ / σ := ⟨_, rfl⟩
  have ha0 : 0 < a := by rw [ha]; positivity
  have ha2 : 3 * σ ^ 2 * a ^ 2 = 2 * κ := by
    rw [ha, div_pow, mul_pow, hr2, Real.sq_sqrt hκ.le]; field_simp
  have hb : (2 / 3 : ℝ) ^ ((3 : ℝ) / 2) * Γ * Real.sqrt κ / σ ^ 2 = σ * Γ * a ^ 3 / κ := by
    have h1 : (2 / 3 : ℝ) ^ ((3 : ℝ) / 2) = r ^ 3 := by
      rw [hr, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    have h2 : Real.sqrt κ ^ 3 = Real.sqrt κ * κ := by
      rw [show Real.sqrt κ ^ 3 = Real.sqrt κ * Real.sqrt κ ^ 2 by ring, Real.sq_sqrt hκ.le]
    rw [h1, ha, div_pow, mul_pow, h2]
    field_simp
  obtain ⟨δ₀, hδ₀⟩ : ∃ δ₀, δ₀ = min (min 1 (a / 2)) (min (Γ * a / (2 * (C + 1)))
      (κ / (2 * (C * a + 1)))) := ⟨_, rfl⟩
  have hδ₀0 : 0 < δ₀ := by
    rw [hδ₀]; apply lt_min (lt_min one_pos (by positivity)); apply lt_min <;> positivity
  refine ⟨δ₀ ^ 2, by positivity,
    σ * ((3 * Γ + C) * a ^ 2) / κ + 2 * C * a * (σ * Γ * a ^ 3 / κ) / κ, fun D hD hDle => ?_⟩
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = Real.sqrt D := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by rw [hδ]; exact Real.sqrt_pos.mpr hD
  have hδle : δ ≤ δ₀ := by
    rw [hδ, show δ₀ = Real.sqrt (δ₀ ^ 2) by rw [Real.sqrt_sq hδ₀0.le]]
    exact Real.sqrt_le_sqrt hDle
  rw [hδ₀] at hδle
  have hδ1 : δ ≤ 1 := hδle.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hδa : δ ≤ a / 2 := hδle.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hδΓ' : δ ≤ Γ * a / (2 * (C + 1)) :=
    hδle.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδκ' : δ ≤ κ / (2 * (C * a + 1)) :=
    hδle.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hδΓ : C * δ ≤ Γ * a / 2 := by
    rw [le_div_iff₀ (by positivity)] at hδΓ'
    nlinarith
  have ht : 2 * C * a * δ ≤ κ := by
    rw [le_div_iff₀ (by positivity)] at hδκ'
    nlinarith [mul_nonneg hC ha0.le]
  obtain ⟨s, hs⟩ : ∃ s, s = ⌊a / δ⌋₊ := ⟨_, rfl⟩
  have hs_le : (s : ℝ) ≤ a / δ := by rw [hs]; exact Nat.floor_le (by positivity)
  have hs_gt : a / δ < (s : ℝ) + 1 := by rw [hs]; exact Nat.lt_floor_add_one _
  have hs1 : 1 ≤ s := by
    rw [hs]; apply Nat.le_floor
    rw [Nat.cast_one, le_div_iff₀ hδ0]; linarith
  have hS1 : (1 : ℝ) ≤ s := by exact_mod_cast hs1
  have hx1 : (s : ℝ) * δ ≤ a := by rwa [le_div_iff₀ hδ0] at hs_le
  have hx2 : a - δ < (s : ℝ) * δ := by
    rw [div_lt_iff₀ hδ0] at hs_gt; linarith
  obtain ⟨hW0, hWb, hγb⟩ := hR s hs1
  have hWu : W s ≤ σ ^ 2 * (s : ℝ) ^ 2 + C * s := by linarith [(abs_le.mp hWb).2]
  have hγl : Γ * (s : ℝ) ^ 2 - C * s ≤ γ s := by linarith [(abs_le.mp hγb).1]
  have hCx : C * δ ≤ Γ * ((s : ℝ) * δ) := by
    have := mul_le_mul_of_nonneg_left (show a / 2 ≤ (s : ℝ) * δ by linarith) hΓ.le
    linarith
  have hP0 : 0 ≤ Γ * ((s : ℝ) * δ) ^ 3 * δ - C * ((s : ℝ) * δ) ^ 2 * δ ^ 2 := by
    have e : Γ * ((s : ℝ) * δ) ^ 3 * δ - C * ((s : ℝ) * δ) ^ 2 * δ ^ 2
        = ((s : ℝ) * δ) ^ 2 * δ * (Γ * ((s : ℝ) * δ) - C * δ) := by ring
    rw [e]; exact mul_nonneg (by positivity) (by linarith)
  have hA := floor_rhs_ge κ σ Γ C a δ s (W s) (γ s) hκ hσ hC ha2 hδ0 hδ1 hS1 hx1 hP0 hW0 hWu hγl
  have hB := floor_alg κ σ Γ C a δ ((s : ℝ) * δ) hκ hσ hΓ hC ha0 hδ0 (by positivity) hx1 hx2.le
    (by linarith) hCx ht
  refine ⟨s, hs1, σ / Real.sqrt 2 * s, ?_⟩
  have hD2 : δ ^ 2 = D := by rw [hδ]; exact Real.sq_sqrt hD.le
  have hD3 : D ^ ((3 : ℝ) / 2) = δ ^ 3 := by
    rw [hδ, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hD.le]; norm_num
  have hD4 : D ^ 2 = δ ^ 4 := by rw [← hD2]; ring
  rw [hb, hD3, hD4, ← hD2]
  exact hB.trans hA

end Kpz.LaxFamily
