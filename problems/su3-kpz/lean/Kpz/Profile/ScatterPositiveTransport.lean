import Kpz.Profile.ScatterPositiveSpan

/-!
# Positivity transfer across a change of sign of the content

Suppose Z and Y anticommute and an auxiliary operator V intertwines
(Z + t)Y with (Z − t)Y. Applied to a joint eigenvector, Y changes
the sign of the Z eigenvalue z and multiplies the V eigenvalue by
(z + t)/(z − t). In the open strip this factor is positive.
-/

noncomputable section

open Matrix

namespace Kpz.Profile.Scatter

variable {ι : Type} [Fintype ι] [DecidableEq ι] {V Z Y : Matrix ι ι ℂ}
  {t z μ : ℝ} {v : ι → ℂ}

def AwayFromZero (Z : Matrix ι ι ℂ) : Prop :=
  ∀ v : ι → ℂ, v ≠ 0 → ∀ z : ℝ, Z *ᵥ v = (z : ℂ) • v → 1 ≤ |z|

def RelativeTransport (V Z Y : Matrix ι ι ℂ) (t : ℝ) : Prop :=
  V * ((Z + (t : ℂ) • 1) * Y) = (Z - (t : ℂ) • 1) * Y * V

omit [DecidableEq ι] in
lemma anticommuting_flip (h : Z * Y = -(Y * Z)) (hz : Z *ᵥ v = (z : ℂ) • v) :
    Z *ᵥ Y *ᵥ v = (-(z : ℂ)) • (Y *ᵥ v) := by
  rw [mulVec_mulVec, h, neg_mulVec, ← mulVec_mulVec, hz, mulVec_smul, neg_smul]

lemma relative_ratio (ht : |t| < 1) (hz : 1 ≤ |z|) :
    z - t ≠ 0 ∧ 0 < (z + t) / (z - t) := by
  have ht' := abs_lt.mp ht
  rcases le_abs.mp hz with h | h
  · exact ⟨by linarith, div_pos (by linarith) (by linarith)⟩
  exact ⟨by linarith, div_pos_of_neg_of_neg (by linarith) (by linarith)⟩

lemma RelativeTransport.eigenvalue (h : RelativeTransport V Z Y t)
    (ha : Z * Y = -(Y * Z)) (ht : |t| < 1) (hg : 1 ≤ |z|)
    (hv : V *ᵥ v = (μ : ℂ) • v) (hz : Z *ᵥ v = (z : ℂ) • v) :
    V *ᵥ Y *ᵥ v = (((z + t) / (z - t) * μ : ℝ) : ℂ) • (Y *ᵥ v) := by
  have he := congrArg (fun M => M *ᵥ v) (show V * _ = _ from h)
  simp only [← mulVec_mulVec, add_mulVec, sub_mulVec, smul_mulVec, one_mulVec, hv, mulVec_smul,
    anticommuting_flip ha hz, ← add_smul, ← sub_smul, smul_smul] at he
  have hn : -(z : ℂ) + t ≠ 0 := by
    have hn' : (z : ℂ) - t ≠ 0 := by exact_mod_cast (relative_ratio ht hg).1
    exact fun h => hn' (by linear_combination -h)
  apply smul_right_injective _ hn
  dsimp only
  rw [he, smul_smul]
  congr 1
  push_cast
  have hn' : (z : ℂ) - t ≠ 0 := by exact_mod_cast (relative_ratio ht hg).1
  field_simp
  ring

lemma RelativeTransport.positive (h : RelativeTransport V Z Y t)
    (hc : Commute V Z) (ha : Z * Y = -(Y * Z)) (hZ : Z.IsHermitian)
    (ht : |t| < 1) (hg : AwayFromZero Z) (hμ : 0 < μ)
    (hv : V *ᵥ v = (μ : ℂ) • v) : Y *ᵥ v ∈ positiveSpan V := by
  apply eigenspace_test (W := (positiveSpan V).comap Y.mulVecLin) hZ hc _ hv
  intro w hw hV z hz
  have hs := hg w hw z hz
  exact positiveSpan_mem (mul_pos (relative_ratio ht hs).2 hμ) (h.eigenvalue ha ht hs hV hz)

end Kpz.Profile.Scatter
