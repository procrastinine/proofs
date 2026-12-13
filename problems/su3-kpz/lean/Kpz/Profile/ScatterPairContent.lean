import Kpz.Profile.ScatterSiteWeights
import Kpz.Profile.ScatterLeadingProjection

/-!
# Unit separation from zero for an equal pair

The sum of two centered rectangular generators on an extra defining
site has spectrum outside the open interval (−1,1). In particular
the two shifted matrices needed to transport the relative generator
at a complex spectral difference are invertible throughout the open
fusion strip.
-/

noncomputable section

open Matrix Module Kpz.CurrentBound

namespace Kpz.Profile.Scatter.RectangleModule

variable {ι : Type} [Fintype ι] [DecidableEq ι] {d a s : ℕ}
  (R : RectangleModule ι d a s)

def pairA := (auxHom ι ι).mapMatrix R.centered
def pairB := (siteHom ι ι).mapMatrix R.centered
def pairZ := R.pairA + R.pairB
def pairY := R.pairA - R.pairB

lemma pairZ_eq : R.pairZ = R.pairAction - ((s : ℂ) - a) • 1 := by
  rw [pairZ, pairA, pairB, centered, map_sub, map_smul, map_one, map_sub, map_smul,
    map_one, pairAction, diagonalAction]
  module

lemma pair_eigenspace_stable (z : ℂ) :
    Stable (End.eigenspace (flatten R.pairAction).mulVecLin z) (totalAction R.pairAction) := by
  intro i j v hv
  have he : flatten R.pairAction *ᵥ v = z • v := End.mem_eigenspace_iff.mp hv
  apply End.mem_eigenspace_iff.mpr
  rw [Matrix.mulVecLin_apply, mulVec_mulVec, ← (total_commute R.pair_bracket i j).eq,
    ← mulVec_mulVec, he, mulVec_smul]

theorem pair_content_gap (ha₀ : 1 ≤ a) (ha : a < d)
    {z : ℂ} (hz : End.HasEigenvalue (flatten R.pairAction).mulVecLin z) :
    1 ≤ |z.re - (s - (a : ℝ))| := by
  obtain ⟨v, hv, hv₀, b, h⟩ := highest_exists (total_bracket R.pair_bracket)
    (R.pair_eigenspace_stable z) hz
  obtain ⟨p, hp, hlast⟩ := final_component hv₀
  have hw := R.leadingTest_spec (h.component hlast) hp
  have hg := hw.gap ha ha₀ p fun _ hk =>
    h.component_dominant R.pair_bracket R.pair_star hv₀ hk
  have he : flatten R.pairAction *ᵥ v = z • v := End.mem_eigenspace_iff.mp hv
  have h₀ := h.content hlast
  rw [he, map_smul] at h₀
  have h₁ : z = removedWeight b p p - p.val := (smul_left_injective ℂ hp) h₀
  rw [h₁, Complex.sub_re, Complex.natCast_re]
  exact hg

theorem pairZ_shift_unit (ha₀ : 1 ≤ a) (ha : a < d) {z : ℂ} (hz : |z.re| < 1) :
    IsUnit (R.pairZ - z • 1) := by
  rw [R.pairZ_eq, sub_sub, ← add_smul, ← MulEquiv.isUnit_map flatten, map_sub, map_smul, map_one,
    ← Matrix.mulVec_injective_iff_isUnit]
  intro x y h
  have he : (flatten R.pairAction - ((s : ℂ) - a + z) • 1) *ᵥ (x - y) = 0 := by
    rw [mulVec_sub, h, sub_self]
  rw [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero] at he
  by_contra hxy
  have h₀ := R.pair_content_gap ha₀ ha (z := (s : ℂ) - a + z)
    (End.hasEigenvalue_of_hasEigenvector (x := x - y)
      (End.hasEigenvector_iff.mpr ⟨End.mem_eigenspace_iff.mpr he, sub_ne_zero.mpr hxy⟩))
  rw [Complex.add_re, Complex.sub_re, Complex.natCast_re, Complex.natCast_re,
    add_sub_cancel_left] at h₀
  exact hz.not_ge h₀

end Kpz.Profile.Scatter.RectangleModule
