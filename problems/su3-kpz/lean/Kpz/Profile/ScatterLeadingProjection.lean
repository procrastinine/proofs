import Kpz.Profile.ScatterPairAction
import Kpz.Profile.ScatterLeadingWeight

/-!
# Projecting a highest vector onto one register

Pairing the first register with its highest vector detects every
highest vector of the pair. If this pairing vanished, commuting each
transfer to the other register would make every matrix coefficient
of the vector zero.
-/

noncomputable section

open Matrix Kpz.Lax
open scoped ComplexOrder

namespace Kpz.Profile.Scatter.RectangleModule

variable {ι : Type} [Fintype ι] [DecidableEq ι] {d a s : ℕ}
  (R : RectangleModule ι d a s) {w : ι × ι → ℂ} {b : Fin d → ℂ}

def pairAction := diagonalAction R.X R.X

lemma pair_bracket : Brackets R.pairAction R.pairAction :=
  diagonalAction_bracket R.bracket R.bracket

lemma pair_star : R.pairActionᴴ = R.pairAction := diagonalAction_star R.herm R.herm

def leadingTest (w : ι × ι → ℂ) := (vectorTest w).comp (tensorRight R.ξ)

lemma leadingTest_apply (v : ι → ℂ) :
    R.leadingTest w v = vectorTest w (pairVector R.ξ v) := rfl

lemma leadingTest_nonzero (hw : Extremal R.pairAction w b) (hw₀ : w ≠ 0) :
    R.leadingTest w ≠ 0 := by
  intro h
  have hL (L : List (Transfer d a)) (v : ι → ℂ) :
      vectorTest w (pairVector (R.create L) v) = 0 := by
    induction L generalizing v with
    | nil => rw [R.create_nil, ← R.leadingTest_apply, h, LinearMap.zero_apply]
    | cons p L ih =>
      have hp : p.src < p.dst := show p.src.val < p.dst.val from lt_of_lt_of_le p.inside p.outside
      have h' := hw.pull R.herm R.herm hp (R.create L) v
      rw [ih, add_zero] at h'
      rw [R.create_cons]
      exact h'
  have hall (u v : ι → ℂ) : pairVector u v ∈ LinearMap.ker (vectorTest w) := by
    have h' : R.creations ≤ (LinearMap.ker (vectorTest w)).comap (tensorLeft v) := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨L,rfl⟩
      exact hL _ _
    exact h' (R.mem_creations u)
  exact hw₀ (dotProduct_star_self_eq_zero.mp (product_basis_full hall w))

lemma leadingTest_weight (hw : Extremal R.pairAction w b) (i : Fin d)
    {v : ι → ℂ} {r : ℝ} (hv : R.leadingTest w v ≠ 0)
    (hr : R.X i i *ᵥ v = (r : ℂ) • v) :
    (b i).re = level a s i + r := by
  have h := dot_mulVec_conj (R.pairAction i i) (pairVector R.ξ v) w
  have hs : (R.pairAction i i)ᴴ = R.pairAction i i := congrArg (fun M => M i i) R.pair_star
  have h₁ : pairVector ((level a s i : ℂ) • R.ξ) v = (level a s i : ℂ) • pairVector R.ξ v :=
    (tensorLeft v).map_smul _ _
  have h₂ : pairVector R.ξ ((r : ℂ) • v) = (r : ℂ) • pairVector R.ξ v :=
    (tensorRight R.ξ).map_smul _ _
  rw [hs, hw.diag, star_smul, smul_dotProduct, pairAction, diagonalAction_tensor,
    R.toPrimitive.highest.diag, hr, h₁, h₂, ← add_smul, dotProduct_smul,
    smul_eq_mul, smul_eq_mul] at h
  have he := mul_right_cancel₀ hv h
  simpa using congrArg Complex.re he

theorem leadingTest_spec (hw : Extremal R.pairAction w b) (hw₀ : w ≠ 0) :
    Leading R (R.leadingTest w) (fun i => (b i).re) := by
  refine ⟨R.leadingTest_nonzero hw hw₀, fun i _ _ hv hr => R.leadingTest_weight hw i hv hr, ?_⟩
  intro i j hij hj v
  have h := hw.pull R.herm R.herm hij R.ξ v
  rw [R.hw.inside j hj i, ite_eq_right hij.ne,
    show pairVector (0 : ι → ℂ) v = 0 from (tensorLeft v).map_zero, map_zero, zero_add] at h
  exact h

end Kpz.Profile.Scatter.RectangleModule
