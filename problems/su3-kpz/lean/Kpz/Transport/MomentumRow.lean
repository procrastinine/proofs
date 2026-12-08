import Kpz.ZeroMomentum.Swap

/-! The rapidity-row inequality at every real momentum, for the concrete permutation
chain. The closed spectral cuts are upper semicontinuous under weak convergence. -/

noncomputable section
open Filter Topology Matrix MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal BoundedContinuousFunction
namespace Kpz.Transport

open Kpz.Fibre Kpz.Rows Kpz.Setting Kpz.ZeroMomentum
variable {d : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ}

/-- Current spectral weight in a closed interval around the origin. -/
def psi (μ : Measure ℝ) (h : ℝ) := (μ (Set.Icc (-h) h)).toReal

/-- Inverse-frequency moment over the closed complementary tail. -/
def rbar (μ : Measure ℝ) (h : ℝ) := ∫ ω in {ω : ℝ | h ≤ |ω|}, |ω|⁻¹ ∂μ
private theorem row_at {c : Consts} (k₀ : ℝ)
    (hrow : ∀ k : ℝ, RowFields c (Kf d) k (xk q k) (ek q k) (fun s => (symGate s 0).Tf k)
      (fun s r => (symGate s (r : ℝ)).Tf k))
    (hd : 2 ≤ d) (hqH : qᴴ = q)
    (hq0 : q ≠ 0) (hq : trace q = 0) {s : ℕ} (hs : 1 ≤ s) (u : ℝ) {h : ℝ} (hh : 0 < h) :
    2 * |u| * gam d s / Wu s u ^ 2 ≤
      Real.sqrt ((1 + (1 - 1 / Wu s u)) * gam d s / Wu s u)
          * Real.sqrt ((Ik q k₀ (Set.Icc (-h) h)).toReal)
        + ‖1 - ((1 - 1 / Wu s u : ℝ) : ℂ) * Complex.exp (-(k₀ : ℂ) * Complex.I)‖ * ∫ ω in {ω : ℝ | h ≤ |ω|}, |ω|⁻¹ ∂(Ik q k₀) := by
  obtain ⟨l, hl⟩ : ∃ l : ℝ, l = 1 - 1 / Wu s u := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = Real.sqrt ((1 + l) * gam d s / Wu s u) := ⟨_, rfl⟩
  have ha0 : 0 ≤ a := by rw [ha]; exact Real.sqrt_nonneg _
  obtain ⟨Ψ₀, hΨ₀⟩ : ∃ Ψ₀ : ℝ, Ψ₀ = (Ik q k₀ (Set.Icc (-h) h)).toReal := ⟨_, rfl⟩
  obtain ⟨R₀, hR₀⟩ : ∃ R₀ : ℝ, R₀ = ∫ ω in {ω : ℝ | h ≤ |ω|}, |ω|⁻¹ ∂(Ik q k₀) := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G : ℝ, G = 2 * |u| * gam d s / Wu s u ^ 2 := ⟨_, rfl⟩
  rw [← hl, ← ha, ← hΨ₀, ← hR₀, ← hG]
  by_contra hcon
  rw [not_le] at hcon
  -- a margin `δ > 0`
  have hcont : Continuous fun δ : ℝ => a * Real.sqrt (Ψ₀ + δ) + (‖1 - (l : ℂ) * Complex.exp (-(k₀ : ℂ) * Complex.I)‖ + δ) * (R₀ + δ) :=
    (continuous_const.mul (Real.continuous_sqrt.comp (continuous_const.add continuous_id))).add
      ((continuous_const.add continuous_id).mul (continuous_const.add continuous_id))
  have hev : ∀ᶠ δ in 𝓝 (0 : ℝ), a * Real.sqrt (Ψ₀ + δ) + (‖1 - (l : ℂ) * Complex.exp (-(k₀ : ℂ) * Complex.I)‖ + δ) * (R₀ + δ) < G :=
    (hcont.tendsto 0).eventually (gt_mem_nhds (by simpa using hcon))
  obtain ⟨δ, hδG, hδ⟩ := ((hev.filter_mono (nhdsWithin_le_nhds (s := Set.Ioi 0))).and
    self_mem_nhdsWithin).exists
  have hδ0 : (0 : ℝ) < δ := hδ
  have hw : ∀ f : ℝ →ᵇ ℝ, Tendsto (fun k => ∫ ω, f ω ∂(Ik q k)) (𝓝 k₀)
      (𝓝 (∫ ω, f ω ∂(Ik q k₀))) := fun f =>
    (continuous_integral_Ik hqH hq0 hq f).tendsto k₀
  have e1 := eventually_real_Icc_le hw h hδ0
  have e2 := eventually_setIntegral_inv_le hw hh hδ0
  have e3 : ∀ᶠ k : ℝ in 𝓝 k₀,
      ‖1 - (l : ℂ) * Complex.exp (-(k : ℂ) * Complex.I)‖ < ‖1 - (l : ℂ) * Complex.exp (-(k₀ : ℂ) * Complex.I)‖ + δ := by
    have hc : Continuous fun k : ℝ => ‖1 - (l : ℂ) * Complex.exp (-(k : ℂ) * Complex.I)‖ := by
      fun_prop
    exact (hc.tendsto k₀).eventually (gt_mem_nhds (lt_add_of_pos_right _ hδ0))
  have hdense : Dense {k : ℝ | Dk k ≠ 0} := Measure.dense_of_ae ae_Dk_ne_zero
  have hmem := mem_closure_iff_nhds.mp (hdense k₀) _ (e1.and (e2.and e3))
  obtain ⟨k, ⟨hk1, hk2, hk3⟩, hk4⟩ := hmem
  have hrk := row_good (hrow k) hd hqH hq0 hq hk4 hs u hh
  rw [← hl, ← ha, ← hG] at hrk
  rw [← hΨ₀] at hk1
  rw [← hR₀] at hk2
  have hRk0 : 0 ≤ ∫ ω in {ω : ℝ | h ≤ |ω|}, |ω|⁻¹ ∂(Ik q k) :=
    integral_nonneg fun ω => inv_nonneg.mpr (abs_nonneg ω)
  have h1 : a * Real.sqrt ((Ik q k (Set.Icc (-h) h)).toReal) ≤ a * Real.sqrt (Ψ₀ + δ) :=
    mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hk1) ha0
  have h2 : ‖1 - (l : ℂ) * Complex.exp (-(k : ℂ) * Complex.I)‖
        * ∫ ω in {ω : ℝ | h ≤ |ω|}, |ω|⁻¹ ∂(Ik q k) ≤ (‖1 - (l : ℂ) * Complex.exp (-(k₀ : ℂ) * Complex.I)‖ + δ) * (R₀ + δ) :=
    mul_le_mul hk3.le hk2 hRk0 (by positivity)
  linarith

/-- The rapidity-row inequality, including the zeros of the momentum dispersion. -/
theorem momentum_row (hd : 2 ≤ d) (hqH : qᴴ = q) (hq0 : q ≠ 0)
    (hq : trace q = 0) (k : ℝ) {s : ℕ} (hs : 1 ≤ s) (u : ℝ) {h : ℝ} (hh : 0 < h) :
    2 * |u| * gam d s / Wu s u ^ 2 ≤
      Real.sqrt ((1 + (1 - 1 / Wu s u)) * gam d s / Wu s u)
          * Real.sqrt (psi (Ik q k) h)
        + ‖1 - ((1 - 1 / Wu s u : ℝ) : ℂ) * Complex.exp (-(k : ℂ) * Complex.I)‖
          * rbar (Ik q k) h := by
  obtain ⟨c, _, _, _, _, _, hrow⟩ := fibre_fields hd
  obtain ⟨G, hG, hdiag, hreal, hne, htr⟩ := exists_real_diag hqH hq0 hq
  have H := row_at k (hrow (G * q * Gᴴ) hdiag hreal hne htr) hd
    (conjTranspose_of_diag_real hdiag hreal) hne htr hs u hh
  simpa only [Ik_conj hG, psi, rbar] using H

end Kpz.Transport
