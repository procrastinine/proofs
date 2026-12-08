import Kpz.LaxChain.Transfer
import Kpz.ZeroMomentum.Interface

/-!
# The second moment from below and the infinite diffusion constant

* `Rbar_tail` (lem:current-moments(vi), first bound):
  `R̄_k(h) = ∫_{|ω|≥h} |ω|⁻¹ dI_k ≤ C h^{-1/3} e^{CΦ(log(1/h))}`, `h = e^{-ℓ}`, `ℓ ≥ 1`.
* `eq_s_zero`, `dichotomy_zero` (kz:eq:s and kz:prop:dichotomy at `k = 0`).
* `two_sided_zero` (kz:thm:two-sided(i) at `k = 0`, lower bound).
* `second_moment_lower` (kz:thm:two-sided(ii)):
  `X₂(t) ≥ c t^{4/3} e^{-CΦ(log t)}` for `t ≥ e`.
* `superlinear` (thm:superlinear): `X₂(t) ≥ c|t| log|t|` for `|t| ≥ t₀`.
-/

set_option linter.unusedSectionVars false

noncomputable section

open Real MeasureTheory Set Filter
open scoped ENNReal Topology

namespace Kpz.LaxChain

/-! ### lem:current-moments(vi), first bound -/

/-- **lem:current-moments(vi)**, first bound: for every `k` and `h = e^{-ℓ}`,
`ℓ ≥ 1`, `∫_{|ω|≥h} |ω|⁻¹ dI_k ≤ C h^{-1/3} e^{CΦ(log(1/h))}`. -/
theorem Rbar_tail (c : LConsts) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (X : LChain c H) (k ℓ : ℝ), 1 ≤ ℓ →
      ∫ ω in {ω | Real.exp (-ℓ) ≤ |ω|}, |ω|⁻¹ ∂(X.I k)
        ≤ C * Real.exp (ℓ / 3 + C * Phi ℓ) := by
  obtain ⟨Ce, hCe, hend⟩ := endpoint_exp c
  obtain ⟨G, hG⟩ : ∃ G : ℝ, G = 1 / (1 - Real.exp (-(1 / 3))) := ⟨_, rfl⟩
  have hG0 : 0 < G := by
    rw [hG]; have : Real.exp (-(1 / 3)) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    have : 0 < 1 - Real.exp (-(1 / 3)) := by linarith
    positivity
  obtain ⟨Cf, hCf⟩ : ∃ Cf : ℝ, Cf = max Ce (Ce * Real.exp (2 / 3) * G + c.ι * Real.exp 2) :=
    ⟨_, rfl⟩
  have hCf1 : Ce ≤ Cf := hCf ▸ le_max_left _ _
  have hCf2 : Ce * Real.exp (2 / 3) * G + c.ι * Real.exp 2 ≤ Cf := hCf ▸ le_max_right _ _
  refine ⟨Cf, hCe.trans hCf1, ?_⟩
  intro H _ _ _ X k ℓ hℓ
  haveI : IsFiniteMeasure (X.I k) := ⟨by rw [X.I_univ k]; simp⟩
  have hΦ0 := Phi_nonneg ℓ
  -- a bounded version of `|ω|⁻¹`
  obtain ⟨f, hf⟩ : ∃ f : ℝ → ℝ, f = fun ω => min |ω|⁻¹ (Real.exp ℓ) := ⟨_, rfl⟩
  have hfm : Measurable f := by rw [hf]; fun_prop
  have hf0 : ∀ ω, 0 ≤ f ω := fun ω => by
    rw [hf]; exact le_min (inv_nonneg.mpr (abs_nonneg _)) (Real.exp_pos _).le
  have hfint : Integrable f (X.I k) :=
    (integrable_const (Real.exp ℓ)).mono' hfm.aestronglyMeasurable (ae_of_all _ (fun ω => by
      rw [Real.norm_of_nonneg (hf0 ω), hf]; exact min_le_right _ _))
  have hinv : ∀ a ω : ℝ, Real.exp (-a) ≤ |ω| → |ω|⁻¹ ≤ Real.exp a := by
    intro a ω h
    have := inv_anti₀ (Real.exp_pos _) h
    rwa [Real.exp_neg, inv_inv] at this
  have hm0 : MeasurableSet {ω : ℝ | Real.exp (-ℓ) ≤ |ω|} :=
    measurableSet_le measurable_const continuous_abs.measurable
  rw [setIntegral_congr_fun hm0 (fun ω hω => by
    show |ω|⁻¹ = f ω
    rw [hf]; exact (min_eq_left (hinv ℓ ω hω)).symm)]
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = ⌊ℓ - 1⌋₊ := ⟨_, rfl⟩
  have hn1 : (n : ℝ) ≤ ℓ - 1 := hn ▸ Nat.floor_le (by linarith)
  have hn2 : ℓ - 1 < (n : ℝ) + 1 := hn ▸ Nat.lt_floor_add_one _
  have hmR : MeasurableSet {ω : ℝ | Real.exp (n - ℓ) ≤ |ω|} :=
    measurableSet_le measurable_const continuous_abs.measurable
  rw [upper_split ℓ n, setIntegral_union (disjoint_upper_split ℓ n) hmR hfint.integrableOn
    hfint.integrableOn]
  -- the band
  have hband := integral_band_le (X.I k) hfint ℓ n (fun j => Real.exp (ℓ - j))
    (fun j _ ω hω => by
      rw [hf]
      exact (min_le_left _ _).trans (hinv (ℓ - j) ω (by rw [neg_sub]; exact hω.1)))
  have hterm : ∀ j ∈ Finset.range n, Real.exp (ℓ - j) * (X.I k (shell ℓ j)).toReal
      ≤ Ce * Real.exp (ℓ / 3 + 2 / 3 + Ce * Phi ℓ) * Real.exp (-(1 / 3)) ^ j := by
    intro j hj
    have hj' : (j : ℝ) + 2 ≤ ℓ := by
      have : (j : ℝ) + 1 ≤ n := by exact_mod_cast Finset.mem_range.mp hj
      linarith
    have h2 := I_shell_le X hCe (hend H X) k ℓ j hj'
    calc Real.exp (ℓ - j) * (X.I k (shell ℓ j)).toReal
        ≤ Real.exp (ℓ - j) * (Ce * Real.exp (-(2 / 3) * (ℓ - j - 1) + Ce * Phi ℓ)) := by
          gcongr
      _ = Ce * (Real.exp (ℓ - j) * Real.exp (-(2 / 3) * (ℓ - j - 1) + Ce * Phi ℓ)) := by ring
      _ = Ce * (Real.exp (ℓ / 3 + 2 / 3 + Ce * Phi ℓ) * Real.exp (j * (-(1 / 3)))) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 2; ring
      _ = Ce * Real.exp (ℓ / 3 + 2 / 3 + Ce * Phi ℓ) * Real.exp (-(1 / 3)) ^ j := by
          rw [Real.exp_nat_mul]; ring
  have hsum := geom_exp_le (1 / 3) (by norm_num) n
  rw [← hG] at hsum
  have hbandB : ∫ ω in band ℓ n, f ω ∂(X.I k)
      ≤ Ce * Real.exp (ℓ / 3 + 2 / 3 + Ce * Phi ℓ) * G := by
    refine hband.trans ((Finset.sum_le_sum hterm).trans ?_)
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left hsum (by positivity)
  -- the rest
  have hrest : ∫ ω in {ω : ℝ | Real.exp (n - ℓ) ≤ |ω|}, f ω ∂(X.I k) ≤ c.ι * Real.exp 2 := by
    have h1 : ∫ ω in {ω : ℝ | Real.exp (n - ℓ) ≤ |ω|}, f ω ∂(X.I k)
        ≤ ∫ _ in {ω : ℝ | Real.exp (n - ℓ) ≤ |ω|}, Real.exp 2 ∂(X.I k) :=
      setIntegral_mono_on hfint.integrableOn (integrable_const _).integrableOn hmR (fun ω hω => by
        rw [hf]
        refine (min_le_left _ _).trans ((hinv (ℓ - n) ω (by rw [neg_sub]; exact hω)).trans ?_)
        exact Real.exp_le_exp.mpr (by linarith))
    rw [setIntegral_const, smul_eq_mul] at h1
    have h2 := I_toReal_le_iota X k {ω : ℝ | Real.exp (n - ℓ) ≤ |ω|}
    have h3 : (X.I k).real {ω : ℝ | Real.exp (n - ℓ) ≤ |ω|} ≤ c.ι := h2
    have := mul_le_mul_of_nonneg_right h3 (Real.exp_pos 2).le
    linarith
  -- combine
  have hE1 : Real.exp (ℓ / 3 + 2 / 3 + Ce * Phi ℓ)
      ≤ Real.exp (2 / 3) * Real.exp (ℓ / 3 + Cf * Phi ℓ) := by
    rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
    have := mul_le_mul_of_nonneg_right hCf1 hΦ0
    linarith
  have hE2 : 1 ≤ Real.exp (ℓ / 3 + Cf * Phi ℓ) :=
    Real.one_le_exp (by have := mul_nonneg (hCe.trans hCf1) hΦ0; linarith)
  have e1 : Ce * Real.exp (ℓ / 3 + 2 / 3 + Ce * Phi ℓ) * G
      ≤ Ce * (Real.exp (2 / 3) * Real.exp (ℓ / 3 + Cf * Phi ℓ)) * G := by gcongr
  have e2 : c.ι * Real.exp 2 ≤ c.ι * Real.exp 2 * Real.exp (ℓ / 3 + Cf * Phi ℓ) :=
    le_mul_of_one_le_right (mul_pos c.ι_pos (Real.exp_pos 2)).le hE2
  have e3 : (Ce * Real.exp (2 / 3) * G + c.ι * Real.exp 2) * Real.exp (ℓ / 3 + Cf * Phi ℓ)
      ≤ Cf * Real.exp (ℓ / 3 + Cf * Phi ℓ) :=
    mul_le_mul_of_nonneg_right hCf2 (Real.exp_pos _).le
  have e4 : Ce * (Real.exp (2 / 3) * Real.exp (ℓ / 3 + Cf * Phi ℓ)) * G
      + c.ι * Real.exp 2 * Real.exp (ℓ / 3 + Cf * Phi ℓ)
      = (Ce * Real.exp (2 / 3) * G + c.ι * Real.exp 2) * Real.exp (ℓ / 3 + Cf * Phi ℓ) := by ring
  linarith

end Kpz.LaxChain

namespace Kpz.ZeroMomentum

/-! ### lem:current-moments(vi), first bound -/

/-- **lem:current-moments(vi)**, first bound, for a chain of Part I. -/
theorem Rbar_tail (c : Consts) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (X : Chain c H) (k ℓ : ℝ), 1 ≤ ℓ →
      ∫ ω in {ω | Real.exp (-ℓ) ≤ |ω|}, |ω|⁻¹ ∂(X.I k)
        ≤ C * Real.exp (ℓ / 3 + C * Phi ℓ) := by
  obtain ⟨C, hC, h⟩ := LaxChain.Rbar_tail (LaxChain.toL c)
  exact ⟨C, hC, fun H _ _ _ X => h H X.toL⟩

/-! ### kz:prop:dichotomy at `k = 0` -/

section Zero

variable {c : Consts} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- `Ψ_0(h) = I_0([-h,h])` (introduction of kz:sec). -/
def Psi0 (X : ChainZero c H) (h : ℝ) : ℝ := (X.I 0 (Icc (-h) h)).toReal

/-- `R̄_0(h) = ∫_{|ω|≥h} |ω|⁻¹ dI_0` (introduction of kz:sec). -/
def Rbar0 (X : ChainZero c H) (h : ℝ) : ℝ := ∫ ω in {ω : ℝ | h ≤ |ω|}, |ω|⁻¹ ∂(X.I 0)

lemma Psi0_nonneg (X : ChainZero c H) (h : ℝ) : 0 ≤ Psi0 X h := ENNReal.toReal_nonneg

lemma Rbar0_nonneg (X : ChainZero c H) (h : ℝ) : 0 ≤ Rbar0 X h :=
  setIntegral_nonneg (measurableSet_le measurable_const continuous_abs.measurable)
    (fun ω _ => inv_nonneg.mpr (abs_nonneg ω))

/-- `R̄_0(h) ≤ 2/h` (kz:eq:Lambda). -/
lemma Rbar0_le (X : ChainZero c H) {h : ℝ} (hh : 0 < h) : Rbar0 X h ≤ 2 / h := by
  haveI : IsFiniteMeasure (X.I 0) := ⟨by rw [X.I_univ 0]; simp⟩
  have hm : MeasurableSet {ω : ℝ | h ≤ |ω|} :=
    measurableSet_le measurable_const continuous_abs.measurable
  have h1 : Rbar0 X h ≤ ∫ _ in {ω : ℝ | h ≤ |ω|}, h⁻¹ ∂(X.I 0) :=
    setIntegral_mono_on
      ((integrable_const h⁻¹).integrableOn.mono' (by
        exact (continuous_abs.measurable.inv).aestronglyMeasurable.restrict) (by
        refine (ae_restrict_iff' hm).mpr (ae_of_all _ (fun ω hω => ?_))
        rw [Real.norm_of_nonneg (inv_nonneg.mpr (abs_nonneg _))]
        exact inv_anti₀ hh hω))
      (integrable_const _).integrableOn hm (fun ω hω => inv_anti₀ hh hω)
  rw [setIntegral_const, smul_eq_mul] at h1
  have h2 : (X.I 0).real {ω : ℝ | h ≤ |ω|} ≤ 2 := I_toReal_le_two X.toChain 0 _
  have h3 := mul_le_mul_of_nonneg_right h2 (inv_nonneg.mpr hh.le)
  rw [div_eq_mul_inv]; linarith

/-- kz:eq:s at `k = 0`, in the slightly stronger form available at `k = 0`:
`2s/(d+1) ≤ 2s² Ψ_0(h)^{1/2} + R̄_0(h)` for every integer `s ≥ 1` and `h > 0`. -/
lemma eq_s_zero (X : ChainZero c H) (s : ℕ) (hs : 1 ≤ s) {h : ℝ} (hh : 0 < h) :
    2 * s / ((c.d : ℝ) + 1) ≤ 2 * s ^ 2 * Real.sqrt (Psi0 X h) + Rbar0 X h := by
  have hrow := X.row0 s h hs hh
  have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hd : (2 : ℝ) ≤ c.d := by exact_mod_cast c.two_le_d
  obtain ⟨W, hW⟩ : ∃ W, W = Wu s (((s : ℝ) + 1) / 2) := ⟨_, rfl⟩
  have hWv : W = ((s : ℝ) + 1) ^ 2 / 2 := by rw [hW]; unfold Wu; ring
  rw [← hW] at hrow
  have hW1 : 1 ≤ W := by rw [hWv]; nlinarith
  have hW0 : 0 < W := by linarith
  obtain ⟨γ, hγ⟩ : ∃ γ, γ = gam c.d s := ⟨_, rfl⟩
  rw [← hγ] at hrow
  have hsd : 0 ≤ (s : ℝ) * (c.d : ℝ) * ((s : ℝ) - 1) :=
    mul_nonneg (by positivity) (by linarith)
  have hsd' : 0 ≤ (s : ℝ) * ((c.d : ℝ) - 1) := mul_nonneg (by positivity) (by linarith)
  have hγle : γ ≤ (s : ℝ) ^ 2 := by
    rw [hγ]; unfold gam
    rw [div_le_iff₀ (by positivity)]; linarith
  have hγge : (s : ℝ) * ((s : ℝ) + 1) / ((c.d : ℝ) + 1) ≤ γ := by
    rw [hγ]; unfold gam
    apply div_le_div_of_nonneg_right _ (by positivity)
    linarith
  have hγ0 : 0 ≤ γ := le_trans (by positivity) hγge
  -- the three terms of the row inequality
  have hL : 2 * |((s : ℝ) + 1) / 2| * γ / W ^ 2 = 4 * γ / ((s : ℝ) + 1) ^ 3 := by
    rw [abs_of_pos (by positivity), hWv]; field_simp <;> ring
  have hsqrt : Real.sqrt ((1 + (1 - 1 / W)) * γ / W) ≤ 2 * s / ((s : ℝ) + 1) := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    have e1 : (1 + (1 - 1 / W)) * γ / W ≤ 2 * γ / W := by
      apply div_le_div_of_nonneg_right _ hW0.le
      have : 0 ≤ 1 / W * γ := by positivity
      linarith
    have e2 : 2 * γ / W ≤ (2 * s / ((s : ℝ) + 1)) ^ 2 := by
      rw [hWv, div_pow]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have := mul_le_mul_of_nonneg_right hγle (sq_nonneg ((s : ℝ) + 1))
      nlinarith
    linarith
  have hlam : |1 - (1 - 1 / W)| = 2 / ((s : ℝ) + 1) ^ 2 := by
    rw [show 1 - (1 - 1 / W) = 1 / W by ring, abs_of_pos (by positivity), hWv]; field_simp
  rw [hL, hlam] at hrow
  have hR := Rbar0_nonneg X h
  have hΨ := Real.sqrt_nonneg (Psi0 X h)
  change 4 * γ / ((s : ℝ) + 1) ^ 3 ≤ Real.sqrt ((1 + (1 - 1 / W)) * γ / W) * Real.sqrt (Psi0 X h)
    + 2 / ((s : ℝ) + 1) ^ 2 * Rbar0 X h at hrow
  have h1 : Real.sqrt ((1 + (1 - 1 / W)) * γ / W) * Real.sqrt (Psi0 X h)
      ≤ 2 * s / ((s : ℝ) + 1) * Real.sqrt (Psi0 X h) := mul_le_mul_of_nonneg_right hsqrt hΨ
  have hs0 : (0 : ℝ) < (s : ℝ) + 1 := by positivity
  -- multiply by `(s+1)²/2`
  have h2 : 2 * γ / ((s : ℝ) + 1) ≤ s * ((s : ℝ) + 1) * Real.sqrt (Psi0 X h) + Rbar0 X h := by
    have e := mul_le_mul_of_nonneg_left (hrow.trans (by linarith : _ ≤ 2 * s / ((s : ℝ) + 1)
      * Real.sqrt (Psi0 X h) + 2 / ((s : ℝ) + 1) ^ 2 * Rbar0 X h))
      (by positivity : (0 : ℝ) ≤ ((s : ℝ) + 1) ^ 2 / 2)
    have l : ((s : ℝ) + 1) ^ 2 / 2 * (4 * γ / ((s : ℝ) + 1) ^ 3) = 2 * γ / ((s : ℝ) + 1) := by
      field_simp <;> ring
    have r : ((s : ℝ) + 1) ^ 2 / 2 * (2 * s / ((s : ℝ) + 1) * Real.sqrt (Psi0 X h)
        + 2 / ((s : ℝ) + 1) ^ 2 * Rbar0 X h)
        = s * ((s : ℝ) + 1) * Real.sqrt (Psi0 X h) + Rbar0 X h := by
      field_simp <;> ring
    rw [l, r] at e; exact e
  have h3 : 2 * s / ((c.d : ℝ) + 1) ≤ 2 * γ / ((s : ℝ) + 1) := by
    rw [div_le_div_iff₀ (by positivity) hs0]
    have hγge' : (s : ℝ) * ((s : ℝ) + 1) ≤ γ * ((c.d : ℝ) + 1) := by
      rw [div_le_iff₀ (by positivity)] at hγge; exact hγge
    linarith
  have h4 : s * ((s : ℝ) + 1) * Real.sqrt (Psi0 X h) ≤ 2 * s ^ 2 * Real.sqrt (Psi0 X h) := by
    apply mul_le_mul_of_nonneg_right _ hΨ; nlinarith
  linarith

/-- **kz:prop:dichotomy(ii)**: `I_0([-h,h]) > 0` for every `h > 0`. -/
theorem dichotomy_zero_pos (X : ChainZero c H) {h : ℝ} (hh : 0 < h) : 0 < Psi0 X h := by
  rcases (Psi0_nonneg X h).lt_or_eq with hp | hp
  · exact hp
  exfalso
  have hd : (0 : ℝ) < (c.d : ℝ) + 1 := by positivity
  obtain ⟨s, hs⟩ := exists_nat_gt ((c.d + 1) / h)
  have hs1 : 1 ≤ s := by
    have : (0 : ℝ) < s := lt_trans (by positivity) hs
    exact_mod_cast this
  have h1 := eq_s_zero X s hs1 hh
  rw [← hp, Real.sqrt_zero, mul_zero, zero_add] at h1
  have h2 := Rbar0_le X hh
  have h3 : 2 * ((c.d : ℝ) + 1) / h < 2 * s := by
    rw [mul_div_assoc]; linarith
  have h4 : 2 / h < 2 * s / ((c.d : ℝ) + 1) := by
    rw [lt_div_iff₀ hd]
    calc 2 / h * ((c.d : ℝ) + 1) = 2 * ((c.d : ℝ) + 1) / h := by ring
      _ < 2 * s := h3
  linarith

/-- `c♯ = 1/(8(d+1)²)` (introduction of kz:sec). -/
def csharp (d : ℕ) : ℝ := 1 / (8 * ((d : ℝ) + 1) ^ 2)

lemma csharp_pos (d : ℕ) : 0 < csharp d := by unfold csharp; positivity

/-- **kz:prop:dichotomy(i)** at `k = 0`: if `Ψ_0(h) ≤ 2c♯`, then
`R̄_0(h) ≥ c♯ Ψ_0(h)^{-1/2}`. -/
theorem dichotomy_zero (X : ChainZero c H) {h : ℝ} (hh : 0 < h)
    (hΨ : Psi0 X h ≤ 2 * csharp c.d) :
    csharp c.d / Real.sqrt (Psi0 X h) ≤ Rbar0 X h := by
  have hd : (0 : ℝ) < (c.d : ℝ) + 1 := by positivity
  obtain ⟨a, ha⟩ : ∃ a, a = Real.sqrt (Psi0 X h) := ⟨_, rfl⟩
  rw [← ha]
  have ha0 : 0 < a := ha ▸ Real.sqrt_pos.mpr (dichotomy_zero_pos X hh)
  have ha1 : a ≤ 1 / (2 * ((c.d : ℝ) + 1)) := by
    rw [ha, Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    calc Psi0 X h ≤ 2 * csharp c.d := hΨ
      _ = (1 / (2 * ((c.d : ℝ) + 1))) ^ 2 := by unfold csharp; field_simp <;> ring
  obtain ⟨x, hx⟩ : ∃ x, x = 1 / (2 * ((c.d : ℝ) + 1) * a) := ⟨_, rfl⟩
  have hx1 : 1 ≤ x := by
    rw [hx, le_div_iff₀ (by positivity)]
    rw [le_div_iff₀ (by positivity)] at ha1
    linarith
  obtain ⟨s, hs⟩ : ∃ s : ℕ, s = ⌊x⌋₊ := ⟨_, rfl⟩
  have hsx : (s : ℝ) ≤ x := hs ▸ Nat.floor_le (by linarith)
  have hxs : x < (s : ℝ) + 1 := hs ▸ Nat.lt_floor_add_one x
  have hs1 : 1 ≤ s := by rw [hs]; exact Nat.le_floor (by simpa using hx1)
  have hs1' : (1 : ℝ) ≤ s := by exact_mod_cast hs1
  have hsx2 : x / 2 ≤ s := by linarith
  have hsa : (s : ℝ) * a ≤ 1 / (2 * ((c.d : ℝ) + 1)) := by
    have e : x * a = 1 / (2 * ((c.d : ℝ) + 1)) := by rw [hx]; field_simp <;> ring
    rw [← e]; exact mul_le_mul_of_nonneg_right hsx ha0.le
  have h1 := eq_s_zero X s hs1 hh
  rw [← ha] at h1
  -- `R̄ ≥ 2s/(d+1) - 2s²a ≥ s/(d+1) ≥ x/(2(d+1))`
  have h2 : (s : ℝ) / ((c.d : ℝ) + 1) ≤ Rbar0 X h := by
    have e1 : 2 * (s : ℝ) ^ 2 * a = 2 * s * (s * a) := by ring
    have e2 : 2 * (s : ℝ) * (s * a) ≤ 2 * s * (1 / (2 * ((c.d : ℝ) + 1))) :=
      mul_le_mul_of_nonneg_left hsa (by positivity)
    have e3 : 2 * (s : ℝ) * (1 / (2 * ((c.d : ℝ) + 1))) = s / ((c.d : ℝ) + 1) := by
      field_simp <;> ring
    have e4 : 2 * (s : ℝ) / ((c.d : ℝ) + 1) = 2 * (s / ((c.d : ℝ) + 1)) := by ring
    linarith
  have h3 : csharp c.d / a ≤ (s : ℝ) / ((c.d : ℝ) + 1) := by
    have e : csharp c.d / a = x / 2 / (2 * ((c.d : ℝ) + 1)) := by
      rw [hx]; unfold csharp; field_simp <;> ring
    rw [e, div_le_div_iff₀ (by positivity) hd]
    have := mul_le_mul_of_nonneg_right hsx2 hd.le
    nlinarith
  linarith

end Zero

/-! ### kz:thm:two-sided(i) at `k = 0`, (ii), and thm:superlinear -/

/-- **kz:thm:two-sided(i)** at `k = 0`, lower bound, with `h = e^{-ℓ}`: there are
`c' > 0` and `C` with `I_0([-h,h]) ≥ c' h^{2/3} e^{-2CΦ(log(1/h))}` for `ℓ ≥ 1`. (The upper
bound is eq:endpoint, `endpoint`.) -/
theorem two_sided_zero (c : Consts) : ∃ c' C : ℝ, 0 < c' ∧ 0 ≤ C ∧
    ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (X : ChainZero c H) (ℓ : ℝ), 1 ≤ ℓ →
      c' * Real.exp (-(2 / 3) * ℓ - 2 * C * Phi ℓ) ≤ Psi0 X (Real.exp (-ℓ)) := by
  obtain ⟨Cr, hCr, hR⟩ := Rbar_tail c
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = max Cr 1 := ⟨_, rfl⟩
  have hC1 : 1 ≤ C := hC ▸ le_max_right _ _
  have hCr' : Cr ≤ C := hC ▸ le_max_left _ _
  obtain ⟨c', hc'⟩ : ∃ c' : ℝ, c' = min (2 * csharp c.d) ((csharp c.d / C) ^ 2) := ⟨_, rfl⟩
  have hcs := csharp_pos c.d
  have hc'0 : 0 < c' := by rw [hc']; exact lt_min (by positivity) (by positivity)
  refine ⟨c', C, hc'0, by linarith, ?_⟩
  intro H _ _ _ X ℓ hℓ
  have hΦ0 := Phi_nonneg ℓ
  have hE : Real.exp (-(2 / 3) * ℓ - 2 * C * Phi ℓ) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by have := mul_nonneg (by linarith : (0 : ℝ) ≤ 2 * C) hΦ0; linarith)
  rcases lt_or_ge (2 * csharp c.d) (Psi0 X (Real.exp (-ℓ))) with hbig | hsmall
  · have e1 : c' ≤ 2 * csharp c.d := hc' ▸ min_le_left _ _
    have e2 : c' * Real.exp (-(2 / 3) * ℓ - 2 * C * Phi ℓ) ≤ c' := mul_le_of_le_one_right hc'0.le hE
    linarith
  · have hpos := dichotomy_zero_pos X (Real.exp_pos (-ℓ))
    have h1 := dichotomy_zero X (Real.exp_pos (-ℓ)) hsmall
    have h2 : Rbar0 X (Real.exp (-ℓ)) ≤ C * Real.exp (ℓ / 3 + C * Phi ℓ) := by
      have := hR H X.toChain 0 ℓ hℓ
      refine this.trans ?_
      have e : Real.exp (ℓ / 3 + Cr * Phi ℓ) ≤ Real.exp (ℓ / 3 + C * Phi ℓ) := by
        apply Real.exp_le_exp.mpr; have := mul_le_mul_of_nonneg_right hCr' hΦ0; linarith
      calc Cr * Real.exp (ℓ / 3 + Cr * Phi ℓ) ≤ C * Real.exp (ℓ / 3 + Cr * Phi ℓ) :=
            mul_le_mul_of_nonneg_right hCr' (Real.exp_pos _).le
        _ ≤ C * Real.exp (ℓ / 3 + C * Phi ℓ) := mul_le_mul_of_nonneg_left e (by linarith)
    obtain ⟨a, ha⟩ : ∃ a, a = Real.sqrt (Psi0 X (Real.exp (-ℓ))) := ⟨_, rfl⟩
    have ha0 : 0 < a := ha ▸ Real.sqrt_pos.mpr hpos
    rw [← ha] at h1
    obtain ⟨E, hE'⟩ : ∃ E, E = Real.exp (ℓ / 3 + C * Phi ℓ) := ⟨_, rfl⟩
    have hE0 : 0 < E := hE' ▸ Real.exp_pos _
    rw [← hE'] at h2
    -- `a ≥ c♯/(C E)`
    have h3 : csharp c.d / (C * E) ≤ a := by
      rw [div_le_iff₀ (by positivity)]
      have := h1.trans h2
      rw [div_le_iff₀ ha0] at this
      linarith
    have h4 : (csharp c.d / (C * E)) ^ 2 ≤ Psi0 X (Real.exp (-ℓ)) := by
      have := pow_le_pow_left₀ (by positivity) h3 2
      rwa [ha, Real.sq_sqrt (Psi0_nonneg X _)] at this
    have h5 : (csharp c.d / (C * E)) ^ 2
        = (csharp c.d / C) ^ 2 * Real.exp (-(2 / 3) * ℓ - 2 * C * Phi ℓ) := by
      have e : Real.exp (-(2 / 3) * ℓ - 2 * C * Phi ℓ) = (E ^ 2)⁻¹ := by
        rw [hE', ← Real.exp_nat_mul, ← Real.exp_neg]; congr 1; push_cast; ring
      rw [e]; field_simp <;> ring
    have e6 : c' ≤ (csharp c.d / C) ^ 2 := hc' ▸ min_le_right _ _
    have e7 := mul_le_mul_of_nonneg_right e6 (Real.exp_pos (-(2 / 3) * ℓ - 2 * C * Phi ℓ)).le
    linarith

lemma kernT_nonneg (t ω : ℝ) : 0 ≤ kernT t ω := by
  unfold kernT
  split_ifs
  · positivity
  · exact div_nonneg (by linarith [Real.cos_le_one (ω * t)]) (sq_nonneg ω)

lemma kernT_le (t ω : ℝ) : kernT t ω ≤ t ^ 2 := by
  unfold kernT
  split_ifs with h
  · exact le_rfl
  · rw [div_le_iff₀ (by positivity)]
    have := Real.one_sub_sq_div_two_le_cos (x := ω * t)
    nlinarith

lemma kernT_ge {t ω : ℝ} (h : |ω * t| ≤ 1) : 43 / 48 * t ^ 2 ≤ kernT t ω := by
  unfold kernT
  split_ifs with h0
  · nlinarith [sq_nonneg t]
  · rw [le_div_iff₀ (by positivity)]
    have := one_sub_cos_ge h
    nlinarith

lemma measurable_kernT (t : ℝ) : Measurable (kernT t) := by
  unfold kernT
  exact Measurable.ite (measurableSet_singleton 0) measurable_const (by fun_prop)

/-- **kz:thm:two-sided(ii)**: there are `c > 0` and `C` with
`X₂(t) ≥ c t^{4/3} e^{-CΦ(log t)}` for `t ≥ e`. -/
theorem second_moment_lower (c : Consts) : ∃ c₀ C : ℝ, 0 < c₀ ∧ 0 ≤ C ∧
    ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (X : ChainZero c H) (t : ℝ), Real.exp 1 ≤ t →
      c₀ * t ^ ((4 : ℝ) / 3) * Real.exp (-C * Phi (Real.log t)) ≤ X2 X.toChain t := by
  obtain ⟨c', C, hc', hC, h2s⟩ := two_sided_zero c
  refine ⟨43 / 48 * c', 2 * C, by positivity, by positivity, ?_⟩
  intro H _ _ _ X t ht
  haveI : IsFiniteMeasure (X.I 0) := ⟨by rw [X.I_univ 0]; simp⟩
  have ht0 : 0 < t := (Real.exp_pos 1).trans_le ht
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = Real.log t := ⟨_, rfl⟩
  have hτ1 : 1 ≤ τ := by rw [hτ, Real.le_log_iff_exp_le ht0]; exact ht
  have htτ : t = Real.exp τ := by rw [hτ, Real.exp_log ht0]
  rw [← hτ]
  have hint : Integrable (kernT t) (X.I 0) :=
    (integrable_const (t ^ 2)).mono' (measurable_kernT t).aestronglyMeasurable
      (ae_of_all _ (fun ω => by rw [Real.norm_of_nonneg (kernT_nonneg t ω)]; exact kernT_le t ω))
  have hX : X2 X.toChain t = ∫ ω, kernT t ω ∂(X.I 0) := X.X2_formula t ht0.le
  obtain ⟨v, hv⟩ : ∃ v, v = Real.exp (-τ) := ⟨_, rfl⟩
  have hvt : v * t = 1 := by rw [hv, htτ, ← Real.exp_add]; simp
  have hm : MeasurableSet (Icc (-v) v) := measurableSet_Icc
  have h1 : ∫ ω in Icc (-v) v, kernT t ω ∂(X.I 0) ≤ ∫ ω, kernT t ω ∂(X.I 0) :=
    setIntegral_le_integral hint (ae_of_all _ (kernT_nonneg t))
  have h2 : ∫ _ in Icc (-v) v, 43 / 48 * t ^ 2 ∂(X.I 0) ≤ ∫ ω in Icc (-v) v, kernT t ω ∂(X.I 0) :=
    setIntegral_mono_on (integrable_const _).integrableOn hint.integrableOn hm (fun ω hω => by
      apply kernT_ge
      rw [abs_mul, abs_of_pos ht0]
      have : |ω| ≤ v := abs_le.mpr ⟨by linarith [hω.1], hω.2⟩
      calc |ω| * t ≤ v * t := mul_le_mul_of_nonneg_right this ht0.le
        _ = 1 := hvt)
  rw [setIntegral_const, smul_eq_mul] at h2
  have h3 := h2s H X τ hτ1
  rw [← hv] at h3
  have h3' : c' * Real.exp (-(2 / 3) * τ - 2 * C * Phi τ) ≤ (X.I 0).real (Icc (-v) v) := h3
  have h4 := mul_le_mul_of_nonneg_left h3' (by positivity : (0 : ℝ) ≤ 43 / 48 * t ^ 2)
  have hr : t ^ ((4 : ℝ) / 3) = Real.exp (4 / 3 * τ) := by
    rw [Real.rpow_def_of_pos ht0, ← hτ, mul_comm]
  have ht2 : t ^ 2 = Real.exp (2 * τ) := by
    rw [htτ, ← Real.exp_nat_mul]; push_cast; ring_nf
  have key : Real.exp (4 / 3 * τ) * Real.exp (-(2 * C) * Phi τ)
      = Real.exp (2 * τ) * Real.exp (-(2 / 3) * τ - 2 * C * Phi τ) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have e : 43 / 48 * c' * t ^ ((4 : ℝ) / 3) * Real.exp (-(2 * C) * Phi τ)
      = 43 / 48 * t ^ 2 * (c' * Real.exp (-(2 / 3) * τ - 2 * C * Phi τ)) := by
    rw [hr, ht2]
    calc 43 / 48 * c' * Real.exp (4 / 3 * τ) * Real.exp (-(2 * C) * Phi τ)
        = 43 / 48 * c' * (Real.exp (4 / 3 * τ) * Real.exp (-(2 * C) * Phi τ)) := by ring
      _ = _ := by rw [key]; ring
  rw [e, hX]
  linarith

/-- **thm:superlinear**: there are `c > 0` and `t₀` with
`X₂(t) ≥ c|t| log|t|` for `|t| ≥ t₀`; in particular `X₂(t)/|t| → ∞`. -/
theorem superlinear (c : Consts) : ∃ c₀ t₀ : ℝ, 0 < c₀ ∧
    ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (X : ChainZero c H) (t : ℝ), t₀ ≤ |t| →
      c₀ * |t| * Real.log |t| ≤ X2 X.toChain t := by
  obtain ⟨c₁, C, hc₁, hC, hlow⟩ := second_moment_lower c
  obtain ⟨Lo, hLo⟩ := Phi_little_o (ε := 1 / (6 * (C + 1))) (by positivity)
  obtain ⟨τ₀, hτ₀⟩ : ∃ τ₀ : ℝ, τ₀ = max 72 Lo := ⟨_, rfl⟩
  refine ⟨c₁, Real.exp τ₀, hc₁, ?_⟩
  intro H _ _ _ X t ht
  -- evenness: `X₂(-t) = X₂(t)`
  have heven : ∀ s, X2 X.toChain (-s) = X2 X.toChain s := by
    intro s
    unfold X2
    congr 1; funext x
    rw [X.ct_neg]
  have hX : X2 X.toChain t = X2 X.toChain |t| := by
    rcases abs_cases t with ⟨h, _⟩ | ⟨h, _⟩
    · rw [h]
    · rw [h, heven]
  rw [hX]
  obtain ⟨u, hu⟩ : ∃ u, u = |t| := ⟨_, rfl⟩
  rw [← hu] at ht ⊢
  have hu0 : 0 < u := (Real.exp_pos _).trans_le ht
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = Real.log u := ⟨_, rfl⟩
  have hττ₀ : τ₀ ≤ τ := by rw [hτ, Real.le_log_iff_exp_le hu0]; exact ht
  have h72 : 72 ≤ τ := le_trans (hτ₀ ▸ le_max_left _ _) hττ₀
  have hLoτ : Lo ≤ τ := le_trans (hτ₀ ▸ le_max_right _ _) hττ₀
  have huτ : u = Real.exp τ := by rw [hτ, Real.exp_log hu0]
  have hu1 : Real.exp 1 ≤ u := by rw [huτ]; exact Real.exp_le_exp.mpr (by linarith)
  have h1 := hlow H X u hu1
  rw [← hτ] at h1
  refine le_trans ?_ h1
  -- `τ ≤ e^{τ/3 - CΦ(τ)}`
  have hΦ : C * Phi τ ≤ τ / 6 := by
    have e1 := hLo τ hLoτ
    have e2 : C * (1 / (6 * (C + 1)) * τ) ≤ τ / 6 := by
      have e3 : C * (1 / (6 * (C + 1))) ≤ 1 / 6 := by
        rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      rw [← mul_assoc]
      have := mul_le_mul_of_nonneg_right e3 (by linarith : (0 : ℝ) ≤ τ)
      linarith
    have := mul_le_mul_of_nonneg_left e1 hC
    linarith
  have hq := Real.quadratic_le_exp_of_nonneg (x := τ / 6) (by linarith)
  have hτexp : τ ≤ Real.exp (τ / 3 - C * Phi τ) := by
    have e1 : Real.exp (τ / 6) ≤ Real.exp (τ / 3 - C * Phi τ) :=
      Real.exp_le_exp.mpr (by linarith)
    have e2 : τ ≤ 1 + τ / 6 + (τ / 6) ^ 2 / 2 := by nlinarith
    linarith
  have hr : u ^ ((4 : ℝ) / 3) * Real.exp (-C * Phi τ) = u * Real.exp (τ / 3 - C * Phi τ) := by
    rw [Real.rpow_def_of_pos hu0, ← hτ, huτ, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
  rw [mul_assoc c₁ (u ^ ((4 : ℝ) / 3)), hr, mul_assoc, ← hτ]
  apply mul_le_mul_of_nonneg_left _ hc₁.le
  exact mul_le_mul_of_nonneg_left hτexp hu0.le

end Kpz.ZeroMomentum
