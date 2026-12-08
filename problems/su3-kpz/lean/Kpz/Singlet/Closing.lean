import Kpz.Singlet.InfiniteX1
import Kpz.Experiment.Wall

/-!
# The closing sentence of thm:singlet-bond

thm:singlet-bond ends: "In particular `X₁(t) ≍ √|t|`, and the linear response
of the transferred charge to a weak polarization step (lem:singlet-response) grows as `√|t|`."

For the singlet-projector chain of def:singlet with `d ≥ 3`, any unitary `J` and any
Hermitian `X ≠ 0` with `Xᵀ J = -J X` (the remark after def:singlet):

* `singlet_response_finite`: on the open chain of `2n` sites, the derivative at `μ = 0` of
  `d^{-2n} Re tr(ρ_μ (Q_L - e^{itH} Q_L e^{-itH}))`, with the product density
  `ρ_μ = ⊗_x (1 + μ s_x X_x)`, is the transfer variance of `Kpz/Singlet/Defs.lean`;
* `singlet_response`: lem:singlet-response for this chain, `∂_μ 𝒫_μ(t)|_{μ=0} = V(t) = χ X₁(t)`;
* `singlet_bond_closing`: **the closing sentence**: there are `0 < c ≤ C` and `t₀ > 0`
  depending only on `d` such that for `|t| ≥ t₀`, `c √|t| ≤ X₁(t) ≤ C √|t|`, and `μ ↦ 𝒫_μ(t)`
  is differentiable at `0` with derivative `R(t)`, `c χ √|t| ≤ R(t) ≤ C χ √|t|`; moreover
  `X₁(t) ≤ C √(1 + |t|)` for all `t`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Filter Matrix Kpz.Lax
open scoped Topology InnerProductSpace

namespace Kpz.Singlet

open Kpz.CurrentBound Kpz.Rows

open Kpz.Experiment

variable {d : ℕ} [NeZero d]

/-- On the open singlet-projector chain of `2n` sites (frame `[1-n, n]`), the time-integrated
current through the middle bond is `Q_L - e^{itH} Q_L e^{-itH}`. -/
lemma emb_leftCharge_sub_evolve {J X : Matrix (Fin d) (Fin d) ℂ} (hX : Xᴴ = X)
    (hXJ : Xᵀ * J = -(J * X)) {n : ℕ} (hn : 0 < n) (t : ℝ) :
    Kpz.Setting.emb (1 - n) (2 * n) (leftCharge X n - evolve J t (leftCharge X n))
      = (sBond J).frameTransfer X (1 - n) (2 * n) t := by
  rw [(sBond J).frameTransfer_eq (sBond_conserves J X hX hXJ) hn t, evolve_eq_evo,
    ← HZ_sBond J (1 - (n : ℤ)) (2 * n), Kpz.Setting.emb_sub, emb_leftCharge, (sBond J).emb_evo,
    emb_leftCharge]

/-- **lem:singlet-response in finite volume, in matrices.** On the open singlet-projector chain
of `2n` sites, with the product density `ρ_μ = ⊗_{1-n ≤ x ≤ n} (1 + μ s_x X_x)`
(`Kpz.Experiment.wallDensity`), the derivative at `μ = 0` of the mean transferred charge
`d^{-2n} Re tr(ρ_μ (Q_L - e^{itH} Q_L e^{-itH}))` is the transfer variance
`d^{-2n} tr((Q_L - e^{itH} Q_L e^{-itH})²)` (`Kpz.Singlet.transferVariance`). -/
theorem singlet_response_finite {J X : Matrix (Fin d) (Fin d) ℂ} (hX : Xᴴ = X)
    (hXJ : Xᵀ * J = -(J * X)) {n : ℕ} (hn : 0 < n) (t : ℝ) :
    HasDerivAt (fun μ : ℝ => (((d : ℂ) ^ (2 * n))⁻¹ * trace (wallDensity X μ (1 - n) (2 * n) *
        (leftCharge X n - evolve J t (leftCharge X n)))).re)
      (transferVariance J X n t) 0 := by
  have h := (frame_response (sBond J) (sBond_conserves J X hX hXJ) hX hn t)
  rw [h.2] at h
  have e : (fun μ : ℝ => (((d : ℂ) ^ (2 * n))⁻¹ * trace (wallDensity X μ (1 - n) (2 * n) *
        (leftCharge X n - evolve J t (leftCharge X n)))).re)
      = fun μ => wallExpectation X μ (1 - n) (2 * n) ((sBond J).frameTransfer X (1 - n) (2 * n) t) := by
    funext μ
    rw [← emb_leftCharge_sub_evolve hX hXJ hn t, wallExpectation_trace hX]
  rw [e, transferVariance_eq_norm J X hX n t,
    ← (sBond J).frameTransfer_eq (sBond_conserves J X hX hXJ) hn t]
  exact h.1

/-- **lem:singlet-response for the singlet-projector chain**: for every
unitary `J` and every Hermitian `X ≠ 0` with `Xᵀ J = -J X`, `μ ↦ 𝒫_μ(t) = ω_μ(∫_0^t τ_u(j_0) du)`
is differentiable at `μ = 0` with derivative `V(t) = χ X₁(t)`. -/
theorem singlet_response {J X : Matrix (Fin d) (Fin d) ℂ} (hJ : J ∈ unitaryGroup (Fin d) ℂ)
    (hX : Xᴴ = X) (hX0 : X ≠ 0) (hXJ : Xᵀ * J = -(J * X)) (t : ℝ) :
    HasDerivAt (polarization (sBond J) X t) ((sBond J).Vt X t) 0 ∧
      (sBond J).Vt X t = susceptibility X * bondX1 (sBond J) X t :=
  ⟨hasDerivAt_polarization (sBond J) (sBond_conserves J X hX hXJ) hX
      (trace_eq_zero_of_skew hJ hXJ) t,
    singlet_vt_eq hJ hX hX0 hXJ t⟩

/-- **The closing sentence of thm:singlet-bond**: for `d ≥ 3` there are constants
`0 < c ≤ C` and `t₀ > 0` depending only on `d` such that for every unitary `J` and every
Hermitian `X ≠ 0` with `Xᵀ J = -J X`, with `χ = tr(X²)/d`:

* `X₁(t) ≤ C √(1 + |t|)` for every `t`;
* for `|t| ≥ t₀`: `c √|t| ≤ X₁(t) ≤ C √|t|` (`X₁(t) ≍ √|t|`);
* the linear response of the transferred charge to the weak polarization step,
  `R(t) = ∂_μ 𝒫_μ(t)|_{μ=0}` with `𝒫_μ(t) = ω_μ(∫_0^t τ_u(j_0) du)` (lem:singlet-response),
  exists for every `t`, and `c χ √|t| ≤ R(t) ≤ C χ √|t|` for `|t| ≥ t₀`. -/
theorem singlet_bond_closing (hd : 3 ≤ d) : ∃ c C t₀ : ℝ, 0 < c ∧ c ≤ C ∧ 0 < t₀ ∧
    ∀ J X : Matrix (Fin d) (Fin d) ℂ, J ∈ unitaryGroup (Fin d) ℂ → Xᴴ = X → X ≠ 0 →
      Xᵀ * J = -(J * X) → ∀ t : ℝ,
        bondX1 (sBond J) X t ≤ C * Real.sqrt (1 + |t|) ∧
        (t₀ ≤ |t| → c * Real.sqrt |t| ≤ bondX1 (sBond J) X t ∧
          bondX1 (sBond J) X t ≤ C * Real.sqrt |t|) ∧
        ∃ R : ℝ, HasDerivAt (polarization (sBond J) X t) R 0 ∧
          (t₀ ≤ |t| → c * susceptibility X * Real.sqrt |t| ≤ R ∧
            R ≤ C * susceptibility X * Real.sqrt |t|) := by
  obtain ⟨c, C, t₀, hc, hC, ht₀, h⟩ := singlet_X1_bounds (d := d) hd
  set C' := max c (C * Real.sqrt (1 + 1 / t₀)) with hC'
  have hCC' : C ≤ C' := by
    have h1 : 1 ≤ Real.sqrt (1 + 1 / t₀) :=
      Real.one_le_sqrt.2 (by have : 0 < 1 / t₀ := by positivity
                             linarith)
    exact (le_mul_of_one_le_right hC.le h1).trans (le_max_right _ _)
  refine ⟨c, C', t₀, hc, le_max_left _ _, ht₀, fun J X hJ hX hX0 hXJ t => ?_⟩
  have hχ : 0 < susceptibility X := chi_pos hX hX0
  obtain ⟨hu, hl⟩ := h J X hJ hX hX0 hXJ t
  -- for `|t| ≥ t₀`, `√(1 + |t|) ≤ √(1 + 1/t₀) √|t|`
  have hsq : t₀ ≤ |t| → C * Real.sqrt (1 + |t|) ≤ C' * Real.sqrt |t| := by
    intro ht
    have hpos : 0 < |t| := lt_of_lt_of_le ht₀ ht
    have h1 : 1 + |t| ≤ (1 + 1 / t₀) * |t| := by
      have : 1 ≤ |t| / t₀ := (one_le_div ht₀).2 ht
      have e : (1 + 1 / t₀) * |t| = |t| + |t| / t₀ := by field_simp
      linarith
    have h2 : Real.sqrt (1 + |t|) ≤ Real.sqrt (1 + 1 / t₀) * Real.sqrt |t| := by
      rw [← Real.sqrt_mul (by positivity)]
      exact Real.sqrt_le_sqrt h1
    calc C * Real.sqrt (1 + |t|) ≤ C * (Real.sqrt (1 + 1 / t₀) * Real.sqrt |t|) :=
          mul_le_mul_of_nonneg_left h2 hC.le
      _ = (C * Real.sqrt (1 + 1 / t₀)) * Real.sqrt |t| := by ring
      _ ≤ C' * Real.sqrt |t| :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _)
  have hX1u : bondX1 (sBond J) X t ≤ C' * Real.sqrt (1 + |t|) :=
    hu.trans (mul_le_mul_of_nonneg_right hCC' (Real.sqrt_nonneg _))
  obtain ⟨hR, hV⟩ := singlet_response hJ hX hX0 hXJ t
  refine ⟨hX1u, fun ht => ⟨hl ht, hu.trans (hsq ht)⟩, (sBond J).Vt X t, hR, fun ht => ?_⟩
  rw [hV]
  have hl' := hl ht
  have hu' := hu.trans (hsq ht)
  constructor
  · calc c * susceptibility X * Real.sqrt |t| = susceptibility X * (c * Real.sqrt |t|) := by ring
      _ ≤ susceptibility X * bondX1 (sBond J) X t := mul_le_mul_of_nonneg_left hl' hχ.le
  · calc susceptibility X * bondX1 (sBond J) X t ≤ susceptibility X * (C' * Real.sqrt |t|) :=
          mul_le_mul_of_nonneg_left hu' hχ.le
      _ = C' * susceptibility X * Real.sqrt |t| := by ring

end Kpz.Singlet
