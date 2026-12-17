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

variable {κ : Type} [Fintype κ] [DecidableEq κ]
  {Y : Matrix (Fin d) (Fin d) (Matrix κ κ ℂ)}
  {z : ι × κ → ℂ}

def leadingTest (z : ι × κ → ℂ) := (vectorTest z).comp (tensorRight R.ξ)

omit [DecidableEq κ] in
lemma leadingTest_apply (v : κ → ℂ) :
    R.leadingTest z v = vectorTest z (pairVector R.ξ v) := rfl

lemma leadingTest_nonzero (hy : Yᴴ = Y)
    (hw : Extremal (diagonalAction R.X Y) z b) (hw₀ : z ≠ 0) :
    R.leadingTest z ≠ 0 := by
  intro h
  have hL (L : List (Transfer d a)) (v : κ → ℂ) :
      vectorTest z (pairVector (R.create L) v) = 0 := by
    induction L generalizing v with
    | nil => rw [R.create_nil, ← R.leadingTest_apply, h, LinearMap.zero_apply]
    | cons p L ih =>
      have hp : p.src < p.dst := show p.src.val < p.dst.val from lt_of_lt_of_le p.inside p.outside
      have h' := hw.pull R.herm hy hp (R.create L) v
      rw [ih, add_zero] at h'
      rw [R.create_cons]
      exact h'
  have hall (u : ι → ℂ) (v : κ → ℂ) : pairVector u v ∈ LinearMap.ker (vectorTest z) := by
    have h' : R.creations ≤ (LinearMap.ker (vectorTest z)).comap (tensorLeft v) := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨L,rfl⟩
      exact hL _ _
    exact h' (R.mem_creations u)
  exact hw₀ (dotProduct_star_self_eq_zero.mp (product_basis_full hall z))

lemma leadingTest_diag (hy : Yᴴ = Y)
    (hw : Extremal (diagonalAction R.X Y) z b) (i : Fin d) (v : κ → ℂ) :
    star (b i) * R.leadingTest z v =
      (level a s i : ℂ) * R.leadingTest z v + R.leadingTest z (Y i i *ᵥ v) := by
  have h := dot_mulVec_conj (diagonalAction R.X Y i i) (pairVector R.ξ v) z
  have hs : (diagonalAction R.X Y i i)ᴴ = diagonalAction R.X Y i i :=
    congrArg (fun M => M i i) (diagonalAction_star R.herm hy)
  have h₁ : pairVector ((level a s i : ℂ) • R.ξ) v = (level a s i : ℂ) • pairVector R.ξ v :=
    (tensorLeft v).map_smul _ _
  rw [hs, hw.diag, star_smul, smul_dotProduct, diagonalAction_tensor,
    R.toPrimitive.highest.diag, h₁, dotProduct_add, dotProduct_smul,
    smul_eq_mul, smul_eq_mul] at h
  exact h

lemma leadingTest_weight (hy : Yᴴ = Y)
    (hw : Extremal (diagonalAction R.X Y) z b) (i : Fin d)
    {v : κ → ℂ} {r : ℝ} (hv : R.leadingTest z v ≠ 0)
    (hr : Y i i *ᵥ v = (r : ℂ) • v) :
    (b i).re = level a s i + r := by
  have h := R.leadingTest_diag hy hw i v
  rw [hr, map_smul, smul_eq_mul, ← add_mul] at h
  simpa using congrArg Complex.re (mul_right_cancel₀ hv h)

lemma leadingTest_kill (hy : Yᴴ = Y) (hw : Extremal (diagonalAction R.X Y) z b)
    {i j : Fin d} (hij : i < j) (hj : j.val < a ∨ a ≤ i.val) (v : κ → ℂ) :
    R.leadingTest z (Y i j *ᵥ v) = 0 := by
  have h := hw.pull R.herm hy hij R.ξ v
  have hk : R.X i j *ᵥ R.ξ = 0 := by
    rcases hj with hl | hr
    · rw [R.hw.inside j hl i,ite_eq_right hij.ne]
    · exact R.hw.outside i hr j
  rw [hk,show pairVector (0 : ι → ℂ) v = 0 from (tensorLeft v).map_zero, map_zero, zero_add] at h
  exact h

theorem leadingTest_spec (hw : Extremal R.pairAction w b) (hw₀ : w ≠ 0) :
    Leading R (R.leadingTest w) (fun i => (b i).re) := by
  refine ⟨R.leadingTest_nonzero R.herm hw hw₀, fun i _ _ hv hr => R.leadingTest_weight R.herm hw i hv hr, ?_⟩
  intro i j hij hj v
  exact R.leadingTest_kill R.herm hw hij (Or.inl hj) v

end Kpz.Profile.Scatter.RectangleModule
