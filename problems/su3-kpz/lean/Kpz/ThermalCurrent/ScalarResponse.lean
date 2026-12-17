import Kpz.ThermalCurrent.ScalarCost
import Kpz.ThermalCurrent.BlockResponse

/-!
# The scalar response from an estimate on one marked interval

The denominator is the exact scalar multiplier. The normalized source
converges to one at a rate controlled by the second moment of the
survival probabilities. The remaining current estimate is a statement
only about the interval containing the observed bond.
-/

noncomputable section
open Kpz.Setting Kpz.ThermalState.Block

namespace Kpz.ThermalCurrent.ScalarBlock

variable {s Λ c D w k K : ℝ} {J b : ℂ} {L : Law}

/-- Normalization of the local current pairing. -/
def rescale (L : Law) (Λ s : ℝ) (g : ℂ →L[ℂ] ℂ) : ℂ →L[ℂ] ℂ :=
  ((L.c⁻¹ * Λ^3 * s : ℝ):ℂ) • g

theorem scale_pair {Y : ℂ} {g : ℂ →L[ℂ] ℂ}
    (hΛ : 0 < Λ) (hs : Λ^2 ≤ s) (hb : ‖g Y - b‖ ≤ D) :
    ‖rescale L Λ s g ((((L.c / (Λ*s)^2):ℝ):ℂ) • Y) - ((Λ/s:ℝ):ℂ)*b‖ ≤ D/Λ := by
  have hc := L.cpos
  have hs₀ := (sq_pos_of_pos hΛ).trans_le hs
  have h₁ : ((L.c⁻¹ * Λ^3 * s : ℝ):ℂ) * (((L.c / (Λ*s)^2):ℝ):ℂ) = ((Λ/s:ℝ):ℂ) := by
    rw [← Complex.ofReal_mul]
    congr 1
    field_simp
  rw [rescale, smul_apply, map_smul, smul_eq_mul, smul_eq_mul,
    ← mul_assoc, h₁, ← mul_sub, norm_mul, Complex.norm_of_nonneg (div_pos hΛ hs₀).le]
  have hd := (norm_nonneg _).trans hb
  refine (mul_le_mul_of_nonneg_left hb (div_pos hΛ hs₀).le).trans ?_
  have h₂ : Λ/s ≤ 1/Λ := by rw [div_le_div_iff₀ hs₀ hΛ, one_mul, ← sq]; exact hs
  exact (mul_le_mul_of_nonneg_right h₂ hd).trans_eq (by ring)

theorem scale_source {P : ℂ →ₗ[ℂ] ℂ} {Y U : ℂ} (h : Y - P Y = U)
    (hΛ : 0 < Λ) (hw : Λ ≤ w) (hc : L.c * K ≤ D)
    (hu : w * ‖((L.c⁻¹:ℝ):ℂ) - U‖ ≤ K) :
    ‖(1:ℂ) - (w:ℂ) • ((((L.c / w):ℝ):ℂ) • Y - P ((((L.c / w):ℝ):ℂ) • Y))‖ ≤ D/Λ := by
  have hw₀ := hΛ.trans_le hw
  have h₁ : (1:ℂ) - (w:ℂ) • ((((L.c / w):ℝ):ℂ) • Y - P ((((L.c / w):ℝ):ℂ) • Y)) =
      (L.c:ℂ) * (((L.c⁻¹:ℝ):ℂ) - U) := by
    rw [map_smul, ← smul_sub, h, smul_smul, ← Complex.ofReal_mul,
      mul_div_cancel₀ _ hw₀.ne', smul_eq_mul, mul_sub, ← Complex.ofReal_mul,
      mul_inv_cancel₀ L.cpos.ne', Complex.ofReal_one]
  rw [h₁, norm_mul, Complex.norm_of_nonneg L.cpos.le, le_div_iff₀ hΛ, mul_assoc, mul_comm _ Λ]
  exact (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right hw (norm_nonneg _)).trans hu)
    L.cpos.le).trans hc

theorem scalar_norm {g : ℂ →L[ℂ] ℂ} (h : ‖g 1‖ ≤ D) : ‖g‖ ≤ D := by
  refine g.opNorm_le_bound ((norm_nonneg _).trans h) fun x => ?_
  have hx : g x = x * g 1 := by rw [← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
  rw [hx, norm_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right h (norm_nonneg _)

/-- For a scalar channel, spin alignment in the response criterion
is an identity. Only the two finite-interval estimates in the last
line concern the marked current. -/
theorem response {e Y : ℕ → ℂ} {E : ℕ → ℕ → ℂ} {g : ℂ →L[ℂ] ℂ} {a : ℝ}
    (hΛ : 1 ≤ Λ) (hs : Λ^2 ≤ s) (hd : 0 < D) (hk : |k| * (Λ*s)^2 ≤ 1)
    (he : ∀ j, ‖e j‖ ≤ 1) (hg : Gap L e ((Λ*s)^2) D)
    (hp : ∀ j n, n ≤ j → ‖E j n‖ ≤ 1)
    (hy : (renewal he hg).Solves (L.source E) Y)
    (hl : ∀ j : ℕ, (Λ*s)^2 * ‖1 - e j‖ ≤ K * (j+1:ℝ)^2)
    (hm : ∀ j n, n ≤ j → (Λ*s)^2 * ‖1 - E j n‖ ≤ K * (n:ℝ)^2)
    (hd₁ : (K+1)*massCost L ≤ D) (hd₂ : L.c*((K+1)*tailCost L) ≤ D)
    (ha : c ≤ |a|) (h₀ : ‖rescale L Λ s g 1‖ ≤ D)
    (h₁ : ‖(a:ℂ)*J - rescale L Λ s g 1‖ ≤ D/Λ)
    (h₂ : ‖g (∑' n, ph k 1 ^ n • Y n) - b‖ ≤ D) :
    Nonempty (BlockResponse J b s Λ c D) := by
  have hΛ' := zero_lt_one.trans_le hΛ
  have hw : Λ ≤ (Λ*s)^2 := by
    have hs' : 1 ≤ s := (one_le_pow₀ hΛ).trans hs
    exact (le_self_pow₀ hΛ (by decide : 2 ≠ 0)).trans
      (pow_le_pow_left₀ hΛ'.le (le_mul_of_one_le_right hΛ'.le hs') _)
  have hw' := hΛ'.trans_le hw
  let R := renewal he hg
  let P := R.transition hw' hd (norm_ph k 1).le (linear he hg)
  let y := ∑' n, ph k 1 ^ n • Y n
  refine ⟨{
    H := ℂ
    P := P
    law := R.phase hw' hd (norm_ph k 1).le (linear he hg)
    f := rescale L Λ s g
    q := 1
    y := (((L.c / (Λ*s)^2):ℝ):ℂ) • y
    a := (((Λ*s)^2:ℝ):ℂ) * (1 - P 1)
    v := a
    weight := by simpa only [Complex.norm_real,Real.norm_eq_abs] using ha
    bounded := ?_
    local_bound := scalar_norm h₀
    local_response := h₁
    spin := ?_
    source := ?_
    pairing := scale_pair hΛ' hs h₂ }⟩
  · rw [norm_mul, Complex.norm_of_nonneg hw'.le]
    exact (denominator hw' hd hk he hg hl).trans hd₁
  · rw [smul_eq_mul, smul_eq_mul, mul_one, sub_self, norm_zero]
    exact (div_pos hd hΛ').le
  · exact scale_source (hy.transform hw' hd (norm_ph k 1).le (linear he hg)
      (L.source_bound hp).1.norm) hΛ' hw hd₂ (source_total hw' hk hp hm)

end Kpz.ThermalCurrent.ScalarBlock
