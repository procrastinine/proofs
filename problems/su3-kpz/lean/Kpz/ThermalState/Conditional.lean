import Kpz.ThermalState.Partial
import Kpz.ThermalState.Order

/-!
# Tracing out a thermal prefix

We weight the partial trace by the Gibbs density on the prefix.
The map is unital and positive. On a prefix observable it is the
ordinary Gibbs expectation multiplied by the identity.
-/

noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Interval
namespace Kpz.ThermalState
open Kpz.Lax Kpz.LaxFamily Kpz.Setting Kpz.Yangian Finset
open Kpz.CurrentBound
variable {d n : ℕ} [NeZero d]

section Density

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- The partition function relative to normalized trace. -/
def normalizer (H : Matrix ι ι ℂ) (β : ℝ) : ℝ := (Fintype.card ι : ℝ)⁻¹ * (partition H β).re

theorem normalizer_pos {H : Matrix ι ι ℂ} (hH : Hᴴ = H) (β : ℝ) :
    0 < normalizer H β := by
  have hc : 0 < (Fintype.card ι:ℝ) := by exact_mod_cast Fintype.card_pos
  exact mul_pos (inv_pos.mpr hc) (partition_pos _ _ hH)

omit [Nonempty ι] in
theorem coe_normalizer {H : Matrix ι ι ℂ} (hH : Hᴴ = H) (β : ℝ) :
    (normalizer H β : ℂ) = ntr (weight H β) := by
  have hn : ((partition H β).re:ℂ) = partition H β := by
    apply Complex.ext <;> simp [partition_im H β hH]
  rw [normalizer, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast, hn]
  rfl

theorem normalizer_gibbs {H : Matrix ι ι ℂ} (hH : Hᴴ = H) (β : ℝ) (A : Matrix ι ι ℂ) :
    (normalizer H β : ℂ) * gibbs H β A = ntr (weight H β * A) := by
  rw [coe_normalizer hH, ntr, ntr, gibbs, mul_assoc, ← partition]
  have hz := partition_ne_zero H β hH
  field_simp

end Density

variable {L X Y : Obs d n} {p : ℕ}

/-- Apply the normalized Gibbs functional on all sites before `p`. -/
def prefixState (p : ℕ) (L : Obs d n) (β : ℝ) (X : Obs d n) :=
  (normalizer L β)⁻¹ • ptrLeft (weight L β * X) p

variable (β : ℝ)

omit [NeZero d] in
theorem prefixState_sub (p : ℕ) (L X Y : Obs d n) :
    prefixState p L β (X-Y) = prefixState p L β X - prefixState p L β Y := by
  rw [prefixState, Matrix.mul_sub, ptrLeft_sub, smul_sub, prefixState, prefixState]

omit [NeZero d] in
theorem prefixState_smul (p : ℕ) (L X : Obs d n) (c : ℝ) :
    prefixState p L β (c • X) = c • prefixState p L β X := by
  rw [← Complex.coe_smul, prefixState, Matrix.mul_smul, ptrLeft_smul,
    smul_comm, prefixState, Complex.coe_smul]

theorem prefixState_before (hL : Lᴴ = L) (hl : Before p L) (hx : Before p X) :
    prefixState p L β X = gibbs L β X • (1 : Obs d n) := by
  rw [prefixState, ptrLeft_before ((hl.boltzmann β).mul hx), ← normalizer_gibbs hL,
    ← Complex.coe_smul, Complex.ofReal_inv, smul_smul, ← mul_assoc,
    inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (normalizer_pos hL β).ne'), one_mul]

theorem prefixState_one (hL : Lᴴ = L) (hl : Before p L) :
    prefixState p L β 1 = 1 := by
  rw [prefixState_before β hL hl Avoid.one, gibbs_one L β hL, one_smul]

theorem prefixState_scalar (hL : Lᴴ = L) (hl : Before p L) (c : ℝ) :
    prefixState p L β (c • (1 : Obs d n)) = c • (1 : Obs d n) := by
  rw [prefixState_smul, prefixState_one β hL hl]

theorem prefixState_positive (hL : Lᴴ = L) (hl : Before p L) (hx : 0 ≤ X) :
    0 ≤ prefixState p L β X := by
  rw [prefixState, ← weight_factor L β hL, Matrix.mul_assoc,
    ptrLeft_cycle (hl.boltzmann _).adjoint, weight_conjTranspose L _ hL]
  refine smul_nonneg (inv_nonneg.mpr (normalizer_pos hL β).le) (ptrLeft_nonneg p ?_)
  simpa only [weight_conjTranspose L _ hL] using sandwich_nonneg hx (weight L (β/2))

theorem prefixState_mono (hL : Lᴴ = L) (hl : Before p L) (h : X ≤ Y) :
    prefixState p L β X ≤ prefixState p L β Y := by
  rw [← sub_nonneg, ← prefixState_sub]
  exact prefixState_positive β hL hl (sub_nonneg.mpr h)

theorem prefixState_norm (hL : Lᴴ = L) (hl : Before p L) (hx : Xᴴ = X) :
    ‖prefixState p L β X‖ ≤ 2 * ‖X‖ := by
  have hlower := lower_of_norm hx (le_refl ‖X‖)
  have hupper := upper_of_norm hx (le_refl ‖X‖)
  let I : Obs d n := ‖X‖ • (1 : Obs d n)
  have h₁ : 0 ≤ I := smul_nonneg (norm_nonneg _) zero_le_one
  have h₂ : 0 ≤ I - X := sub_nonneg.mpr hupper
  have h₃ : I - X ≤ (2*‖X‖) • (1 : Obs d n) := by
    rw [two_mul, add_smul, sub_eq_add_neg]
    exact add_le_add le_rfl (neg_le.mp hlower)
  have h₄ := prefixState_positive β hL hl h₂
  have h₅ := prefixState_mono β hL hl h₃
  rw [prefixState_scalar β hL hl] at h₅
  have h₆ := norm_of_upper h₄ (by positivity) h₅
  have h₇ : ‖I‖ ≤ 2 * ‖X‖ := by
    rw [show I = ‖X‖ • (1 : Obs d n) from rfl, norm_smul, norm_one, mul_one,
      Real.norm_of_nonneg (norm_nonneg X)]
    linarith [norm_nonneg X]
  have he : prefixState p L β X = I - prefixState p L β (I-X) := by
    rw [prefixState_sub, show prefixState p L β I = I from prefixState_scalar β hL hl _]
    abel
  rw [he]
  exact (CStarAlgebra.norm_sub_le_max_of_nonneg h₁ h₄).trans (max_le h₇ h₆)

theorem prefixState_after (p : ℕ) (L X : Obs d n) : After p (prefixState p L β X) :=
  (after_ptrLeft _ _).real _

omit [NeZero d] in
theorem prefixState_inside {q : ℕ} (hL : Before q L) (hX : Before q X) :
    Before q (prefixState p L β X) :=
  (before_ptrLeft ((hL.boltzmann _).mul hX) _).real _

end Kpz.ThermalState
