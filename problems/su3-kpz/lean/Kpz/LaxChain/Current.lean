import Kpz.LaxChain.Improve

/-!
# thm:current, first part

Every `h > 1` is attainable (`h_j = 1 + 4/(j+1)`, lem:seed and lem:improve); for every
`0 < α < 2/3` there is `C`, depending only on the constants `c` and on `α`, with
`I_k([-v,v]) ≤ C v^α` for all `k` and `v > 0`: `Kpz.LaxChain.current` for an `LChain`
(thm:lax-family), and `Kpz.current` for a chain of Part I.
-/

set_option linter.unusedSectionVars false

noncomputable section

open Real MeasureTheory Set Filter
open scoped InnerProductSpace ENNReal

namespace Kpz.LaxChain

/-- `h_j = 1 + 4/(j+1)` is attainable for every `j ≥ 1` (proof of thm:current, first part). -/
theorem attainable_seq (c : LConsts) (j : ℕ) : Attainable c (1 + 4 / ((j : ℝ) + 2)) := by
  induction j with
  | zero =>
    have := seed c
    convert this using 1; norm_num
  | succ j ih =>
    have hj : (0 : ℝ) < (j : ℝ) + 2 := by positivity
    have h4 : 0 < 4 / ((j : ℝ) + 2) := by positivity
    have h1 : 1 < 1 + 4 / ((j : ℝ) + 2) := by linarith
    have := improve c _ h1 ih
    convert this using 1
    push_cast
    field_simp <;> ring

/-- Every `h > 1` is attainable (proof of thm:current, first part). -/
theorem attainable_of_one_lt (c : LConsts) {h : ℝ} (hh : 1 < h) : Attainable c h := by
  obtain ⟨j, hj⟩ := exists_nat_gt (4 / (h - 1))
  apply (attainable_seq c j).mono
  have hpos : 0 < h - 1 := by linarith
  have hj2 : (0 : ℝ) < (j : ℝ) + 2 := by positivity
  rw [div_lt_iff₀ hpos] at hj
  have : 4 / ((j : ℝ) + 2) ≤ h - 1 := by
    rw [div_le_iff₀ hj2]; nlinarith
  linarith

/-- thm:current, first part, at a good fibre, with a constant depending only on `c` and `α`. -/
theorem current_fibre (c : LConsts) (α : ℝ) (hα0 : 0 < α) (hα : α < 2 / 3) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      [CompleteSpace H] (k : ℝ) (I S : Measure ℝ) (_F : LFibre c H k I S), I univ = ENNReal.ofReal c.ι →
      ∀ v : ℝ, 0 < v → (I (Icc (-v) v)).toReal ≤ C * v ^ α := by
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = 1 / α - 1 / 2 := ⟨_, rfl⟩
  have hm1 : 1 < m := by
    rw [hm]; have : 3 / 2 < 1 / α := by rw [lt_div_iff₀ hα0]; linarith
    linarith
  obtain ⟨h, hh⟩ : ∃ h : ℝ, h = 1 + (m - 1) / 3 := ⟨_, rfl⟩
  obtain ⟨h', hh'⟩ : ∃ h' : ℝ, h' = 1 + 2 * (m - 1) / 3 := ⟨_, rfl⟩
  have hh1 : 1 < h := by rw [hh]; linarith
  have hhh' : h < h' := by rw [hh, hh']; linarith
  have hh'm : h' < m := by rw [hh']; linarith
  have hh'0 : 0 < h' + 1 / 2 := by linarith
  obtain ⟨W₀, hW₀⟩ := attainable_of_one_lt c hh1 h' hhh'
  obtain ⟨W₁, hW₁⟩ : ∃ W₁ : ℝ, W₁ = max W₀ 1 := ⟨_, rfl⟩
  have hW₁1 : 1 ≤ W₁ := hW₁ ▸ le_max_right _ _
  have hW₁0 : W₀ ≤ W₁ := hW₁ ▸ le_max_left _ _
  obtain ⟨v₀, hv₀⟩ : ∃ v₀ : ℝ, v₀ = W₁ ^ (-(h' + 1 / 2)) := ⟨_, rfl⟩
  have hv₀pos : 0 < v₀ := by rw [hv₀]; exact Real.rpow_pos_of_pos (by linarith) _
  have hv₀1 : v₀ ≤ 1 := hv₀ ▸ Real.rpow_le_one_of_one_le_of_nonpos hW₁1 (by linarith)
  have hexp : α ≤ 2 / (2 * h' + 1) := by
    rw [le_div_iff₀ (by linarith)]
    have : (2 * h' + 1) < 2 / α := by
      rw [hm] at hh'm
      have e : 2 / α = 2 * (1 / α) := by ring
      rw [e]; linarith
    rw [lt_div_iff₀ hα0] at this
    linarith
  have hCW := c.CW_pos
  have hι := c.ι_pos
  refine ⟨max ((1 + c.CW) ^ 2) (c.ι / v₀ ^ α), by positivity, ?_⟩
  intro H _ _ _ k I S F hI v hv
  have hIfin : I (Icc (-v) v) ≠ ⊤ := by
    apply ne_top_of_le_ne_top (b := I univ) (by rw [hI]; simp) (measure_mono (subset_univ _))
  have hne1 : h' + 1 / 2 ≠ 0 := by linarith
  have hne2 : 2 * h' + 1 ≠ 0 := by linarith
  obtain ⟨p, hp⟩ : ∃ p : ℝ, p = 1 / (2 * h' + 1) := ⟨_, rfl⟩
  have hq : 1 / (h' + 1 / 2) = 2 * p := by
    rw [hp, show h' + 1 / 2 = (2 * h' + 1) / 2 by ring, one_div_div]; ring
  have hph : 2 * p * h' = 1 - p := by
    rw [hp]; field_simp [hne2] <;> ring
  have hp2 : 2 / (2 * h' + 1) = 2 * p := by rw [hp]; ring
  by_cases hvv : v ≤ v₀
  · -- small v: use the attainable product
    obtain ⟨W, hW⟩ : ∃ W : ℝ, W = v ^ (-(1 / (h' + 1 / 2))) := ⟨_, rfl⟩
    have hWge : W₁ ≤ W := by
      have h1 : v ^ (-(1 / (h' + 1 / 2))) ≥ v₀ ^ (-(1 / (h' + 1 / 2))) :=
        Real.rpow_le_rpow_of_nonpos hv hvv (by
          have : 0 < 1 / (h' + 1 / 2) := by positivity
          linarith)
      have h2 : v₀ ^ (-(1 / (h' + 1 / 2))) = W₁ := by
        rw [hv₀, ← Real.rpow_mul (by linarith)]
        have : -(h' + 1 / 2) * -(1 / (h' + 1 / 2)) = 1 := by
          rw [neg_mul_neg, mul_one_div_cancel hne1]
        rw [this, Real.rpow_one]
      rw [hW]; linarith
    have hW0 : 0 < W := by rw [hW]; positivity
    obtain ⟨G, hG, hGx, hGc⟩ := hW₀ H k I S F hI W (hW₁0.trans hWge)
    have hGx' : ‖prodOp F.T G F.x‖ ≤ v ^ (1 / (2 * h' + 1)) := by
      have : ‖prodOp F.T G F.x‖ ≤ Real.sqrt W⁻¹ := Real.le_sqrt_of_sq_le hGx
      refine this.trans (le_of_eq ?_)
      rw [hW, Real.sqrt_eq_rpow, ← Real.rpow_neg_one, ← Real.rpow_mul hv.le,
        ← Real.rpow_mul hv.le]
      congr 1; rw [hq, ← hp]; ring
    have hcost : c.CW * (cost G : ℝ) * v ≤ c.CW * v ^ (1 / (2 * h' + 1)) := by
      have : (cost G : ℝ) * v ≤ v ^ (1 / (2 * h' + 1)) := by
        calc (cost G : ℝ) * v ≤ W ^ h' * v := by gcongr
          _ = v ^ (1 / (2 * h' + 1)) := by
              rw [hW, ← Real.rpow_mul hv.le]
              conv_lhs => rw [show v ^ (-(1 / (h' + 1 / 2)) * h') * v
                = v ^ (-(1 / (h' + 1 / 2)) * h') * v ^ (1 : ℝ) by rw [Real.rpow_one]]
              rw [← Real.rpow_add hv]
              congr 1; rw [hq, ← hp]; linarith
      calc c.CW * (cost G : ℝ) * v = c.CW * ((cost G : ℝ) * v) := by ring
        _ ≤ _ := by gcongr
    have hE := F.E_x_le v hv G hG
    have hEv : ‖F.E v F.x‖ ≤ (1 + c.CW) * v ^ (1 / (2 * h' + 1)) := by linarith
    rw [F.I_Icc v]
    have hv1 : v ≤ 1 := hvv.trans hv₀1
    have hpow : v ^ (2 / (2 * h' + 1)) ≤ v ^ α :=
      Real.rpow_le_rpow_of_exponent_ge hv hv1 hexp
    calc ‖F.E v F.x‖ ^ 2 ≤ ((1 + c.CW) * v ^ (1 / (2 * h' + 1))) ^ 2 := by
          gcongr
      _ = (1 + c.CW) ^ 2 * v ^ (2 / (2 * h' + 1)) := by
          rw [mul_pow]; congr 1
          rw [← Real.rpow_natCast, ← Real.rpow_mul hv.le, hp2, ← hp]; congr 1; push_cast; ring
      _ ≤ (1 + c.CW) ^ 2 * v ^ α := by gcongr
      _ ≤ max ((1 + c.CW) ^ 2) (c.ι / v₀ ^ α) * v ^ α := by gcongr; exact le_max_left _ _
  · -- large v: `I_k(ℝ) = ι`
    push_neg at hvv
    have hle : (I (Icc (-v) v)).toReal ≤ c.ι := by
      have : I (Icc (-v) v) ≤ ENNReal.ofReal c.ι := hI ▸ measure_mono (subset_univ _)
      exact ENNReal.toReal_le_of_le_ofReal hι.le this
    have hv0α : 0 < v₀ ^ α := by positivity
    have : 1 ≤ v ^ α / v₀ ^ α := by
      rw [le_div_iff₀ hv0α, one_mul]
      exact Real.rpow_le_rpow hv₀pos.le hvv.le hα0.le
    calc (I (Icc (-v) v)).toReal ≤ c.ι := hle
      _ ≤ c.ι * (v ^ α / v₀ ^ α) := by nlinarith
      _ = c.ι / v₀ ^ α * v ^ α := by ring
      _ ≤ max ((1 + c.CW) ^ 2) (c.ι / v₀ ^ α) * v ^ α := by gcongr; exact le_max_right _ _

/-- **thm:current, first part**: for every `0 < α < 2/3` there is `C` (depending
only on the constants `c`, i.e. on `d`, and on `α`) with `I_k([-v,v]) ≤ C v^α` for every
`k ∈ ℝ` and every `v > 0`. -/
theorem current (c : LConsts) (α : ℝ) (hα0 : 0 < α) (hα : α < 2 / 3) :
    ∃ C : ℝ, ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (X : LChain c H) (k v : ℝ), 0 < v → (X.I k (Icc (-v) v)).toReal ≤ C * v ^ α := by
  obtain ⟨C₀, hC₀, hfib⟩ := current_fibre c α hα0 hα
  refine ⟨C₀ * 2 ^ α, ?_⟩
  intro H _ _ _ X k v hv
  have hv2 : 0 < 2 * v := by linarith
  have hb : 0 ≤ C₀ * (2 * v) ^ α := by positivity
  -- almost every k: the open interval (-2v, 2v)
  have hae : ∀ᵐ k', X.I k' (Ioo (-(2 * v)) (2 * v)) ≤ ENNReal.ofReal (C₀ * (2 * v) ^ α) := by
    filter_upwards [X.ae_good] with k' hk'
    have h1 := hfib H k' (X.I k') (X.S k') (X.fib k' hk') (X.I_univ k') (2 * v) hv2
    have hfin : X.I k' (Icc (-(2 * v)) (2 * v)) ≠ ⊤ :=
      ne_top_of_le_ne_top (b := X.I k' univ) (by rw [X.I_univ]; exact ENNReal.ofReal_ne_top)
        (measure_mono (subset_univ _))
    calc X.I k' (Ioo (-(2 * v)) (2 * v)) ≤ X.I k' (Icc (-(2 * v)) (2 * v)) :=
          measure_mono Ioo_subset_Icc_self
      _ ≤ ENNReal.ofReal (C₀ * (2 * v) ^ α) := (ENNReal.le_ofReal_iff_toReal_le hfin hb).mpr h1
  have hall := X.extend _ _ isOpen_Ioo hae k
  have hsub : Icc (-v) v ⊆ Ioo (-(2 * v)) (2 * v) := by
    intro x hx; constructor <;> linarith [hx.1, hx.2]
  have h2 : X.I k (Icc (-v) v) ≤ ENNReal.ofReal (C₀ * (2 * v) ^ α) :=
    (measure_mono hsub).trans hall
  calc (X.I k (Icc (-v) v)).toReal ≤ C₀ * (2 * v) ^ α := ENNReal.toReal_le_of_le_ofReal hb h2
    _ = C₀ * 2 ^ α * v ^ α := by rw [Real.mul_rpow (by norm_num) hv.le]; ring

end Kpz.LaxChain

/-! ### The chains of Part I -/

namespace Kpz

variable (c : Consts)

/-- **thm:current, first part** for a chain of Part I, through `Kpz.Chain.toL`. -/
theorem current (α : ℝ) (hα0 : 0 < α) (hα : α < 2 / 3) :
    ∃ C : ℝ, ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (X : Chain c H) (k v : ℝ), 0 < v → (X.I k (Icc (-v) v)).toReal ≤ C * v ^ α := by
  obtain ⟨C, hC⟩ := LaxChain.current (LaxChain.toL c) α hα0 hα
  exact ⟨C, fun H _ _ _ X => hC H X.toL⟩

end Kpz
