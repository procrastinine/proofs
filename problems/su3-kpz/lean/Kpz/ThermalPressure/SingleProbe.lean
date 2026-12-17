import Kpz.ThermalPressure.Rectangles

/-!
# Recovering the time coefficient at one fixed auxiliary rectangle

The expansion on the real axis suffices for this direction. The auxiliary
width can stay fixed as the rapidity increases without bound.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.ThermalDefect
open Kpz.ThermalState Kpz.Rows.Finite Filter Metric
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder Topology
open Kpz.Yangian.Thermodynamic
open Kpz.Yangian.Cells Kpz.Yangian.Periodic Kpz.Yangian.Cells.Displacement
open Kpz.Profile Kpz.Profile.Cut Kpz.ThermalState.Fusion
open Kpz.ThermalHierarchy Kpz.Profile.Cut.Jet

variable {d N k m : ℕ} [NeZero d] [NeZero m] {G : LieAlg N} {V : Rep G (Fin d)}
    {Q : RationalSquare V} {site i : RowIndex k}
    {α : Type} [Fintype α] [DecidableEq α] {A : Rep G α}
    {J I L : Type} [Fintype J] [Fintype I] [Fintype L]
    {D : ℕ} {b : ℂ}


namespace Kpz.ThermalPressure

variable {J₀ : ℂ} {F : Family k}

omit [NeZero d] in
private lemma quadratic_bounds (i : RowIndex k) {u : ℝ} (hu : 0 < u)
    (hh : Fusion.width i + Scatter.Cell.height i.1 ≤ u) :
    quadratic i u ≠ 0 ∧ ‖quadratic i u‖ ≤ 2 * scale i u ^ 2 := by
  have h : quadratic i u =
      (((u^2 + (Fusion.width i + Scatter.Cell.height i.1)^2/4) : ℝ) : ℂ) := by
    rw [quadratic]
    push_cast
    rfl
  have h₀ := Fusion.width_pos i
  have he := Scatter.Cell.height_pos i.1
  have hs : u ≤ scale i u := by
    rw [scale,Complex.ofReal_re,abs_of_pos hu]
    linarith
  rw [h,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)]
  refine ⟨Complex.ofReal_ne_zero.mpr (by positivity),?_⟩
  have h₁ := pow_le_pow_left₀ hu.le hs 2
  have h₂ := pow_le_pow_left₀ (show 0 ≤ Fusion.width i + Scatter.Cell.height i.1 by positivity) hh 2
  linarith [sq_nonneg u]

theorem WidthExpansion.extract (h : WidthExpansion F J₀) (i : RowIndex k) :
    Tendsto (fun u : ℝ => quadratic i u ^ 2 / (variance i:ℂ) * F i u) atTop (𝓝 J₀) := by
  obtain ⟨Y,hA,hY,-⟩ := h
  obtain ⟨C,hC,hR⟩ := hY.error
  obtain ⟨R,-,hr⟩ := Remote.and hA hR
  have hv := variance_pos i
  have hw := Fusion.width_pos i
  rw [Metric.tendsto_nhds]
  intro ε he
  let B := 4 * C * Fusion.width i ^ 2 / variance i
  filter_upwards [eventually_gt_atTop 0,eventually_ge_atTop R,
    eventually_ge_atTop (Fusion.width i + Scatter.Cell.height i.1),eventually_gt_atTop (B / ε)]
    with u hu hr' hh hε
  let s := scale i u
  have hs : u ≤ s := by
    simp only [s,scale,Complex.ofReal_re,abs_of_pos hu]
    linarith
  have hp := hu.trans_le hs
  obtain ⟨hag,he'⟩ := hr i u (by simpa using hr'.trans hs)
  change ‖Y i u - J₀ * leading i u‖ ≤ C * Fusion.width i ^ 2 / s^5 at he'
  obtain ⟨hn,hq⟩ := quadratic_bounds i hu hh
  have hc : (variance i:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hv.ne'
  have hi : quadratic i u ^ 2 / (variance i:ℂ) * leading i u = 1 := by
    rw [leading]
    field_simp
  have hdiff : quadratic i u ^ 2 / (variance i:ℂ) * Y i u - J₀ =
      quadratic i u ^ 2 / (variance i:ℂ) * (Y i u - J₀ * leading i u) := by
    rw [mul_sub,mul_left_comm _ J₀,hi,mul_one]
  rw [dist_eq_norm,← hag (real_inside u),hdiff,norm_mul,norm_div,norm_pow,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos hv]
  calc
    _ ≤ (2*s^2)^2 / variance i * (C * Fusion.width i^2 / s^5) :=
      mul_le_mul (div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hq 2) hv.le)
        he' (norm_nonneg _) (by positivity)
    _ = B / s := by unfold B; field_simp; ring
    _ < ε := (div_lt_iff₀ hp).mpr (by
      rw [mul_comm]
      exact (div_lt_iff₀ he).mp (hε.trans_le hs))


theorem WidthExpansion.unique {G : Family k} {J₁ : ℂ} (h : WidthExpansion F J₀)
    (g : WidthExpansion G J₁) (i : RowIndex k)
    (he : ∀ᶠ u : ℝ in atTop, F i u = G i u) : J₀ = J₁ := by
  refine tendsto_nhds_unique (h.extract i) ((g.extract i).congr' ?_)
  filter_upwards [he] with x hx
  rw [hx]

open Kpz.ThermalDefect.Slots

variable {P : PhysicalFamily Q site} {A : ∀ i, Rep G (P.rows i).Aux}

theorem one_probe (h : ∀ i, Chart (P.rows i) (A i) i D)
    (g : ∀ i, SwapChart (A i))
    (ht : ∀ i j l, ntr ((A i).T j * (A i).T l) = if j=l then (variance i:ℂ)*b else 0)
    (L : Line Q m) (t : ℝ) (i : RowIndex k) :
    Tendsto (fun u : ℝ => quadratic i u ^ 2 / (variance i:ℂ) *
      Complex.log (ratios L P.rows t i u)) atTop (𝓝 (endEnergy L b t)) :=
  (rectangular_width h g ht L t 0).extract i

end Kpz.ThermalPressure
