import Kpz.Profile.ScatterGraph
import Kpz.Profile.ScatterFlatten

/-!
# Recovering independent factors at unequal real rapidities

Put S = X + Y − ix and C = (X − ix)Y. If the Hermitian matrices
X and Y have scalar squares, then S Y = C + Y². The imaginary shift
makes S invertible for any nonzero real x. Thus a subspace invariant
under all entries of the monodromy coefficients is invariant under
the two individual auxiliary actions.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix Kpz.Lax Kpz.CurrentBound
open scoped ComplexConjugate

namespace Kpz.Profile.Scatter

variable {ι d : Type} [Fintype ι] [DecidableEq ι] [Fintype d] [DecidableEq d]

def Stable (K : Submodule ℂ (ι → ℂ)) (X : Matrix d d (Matrix ι ι ℂ)) : Prop :=
  ∀ i j v, v ∈ K → X i j *ᵥ v ∈ K

namespace Stable

variable {K : Submodule ℂ (ι → ℂ)} {X Y : Matrix d d (Matrix ι ι ℂ)}

lemma zero : Stable K (0 : Matrix d d (Matrix ι ι ℂ)) := by
  intro i j v _
  rw [Matrix.zero_apply, zero_mulVec]
  exact K.zero_mem

lemma one : Stable K (1 : Matrix d d (Matrix ι ι ℂ)) := by
  intro i j v hv
  by_cases h : i = j
  · subst j
    rw [Matrix.one_apply_eq, one_mulVec]
    exact hv
  rw [Matrix.one_apply_ne h, zero_mulVec]
  exact K.zero_mem

lemma add (hx : Stable K X) (hy : Stable K Y) : Stable K (X + Y) := by
  intro i j v hv
  rw [Matrix.add_apply, add_mulVec]
  exact K.add_mem (hx i j v hv) (hy i j v hv)

lemma sub (hx : Stable K X) (hy : Stable K Y) : Stable K (X - Y) := by
  intro i j v hv
  rw [Matrix.sub_apply, sub_mulVec]
  exact K.sub_mem (hx i j v hv) (hy i j v hv)

lemma smul (c : ℂ) (hx : Stable K X) : Stable K (c • X) := by
  intro i j v hv
  rw [Matrix.smul_apply, smul_mulVec]
  exact K.smul_mem c (hx i j v hv)

lemma mul (hx : Stable K X) (hy : Stable K Y) : Stable K (X * Y) := by
  intro i j v hv
  rw [Matrix.mul_apply, sum_mulVec]
  refine K.sum_mem fun k _ => ?_
  rw [← mulVec_mulVec]
  exact hx i k _ (hy k j v hv)

def space (K : Submodule ℂ (ι → ℂ)) : Submodule ℂ (Matrix d d (Matrix ι ι ℂ)) where
  carrier := {X | Stable K X}
  zero_mem' := zero
  add_mem' := add
  smul_mem' c _ h := h.smul c

lemma cancel (hs : Stable K X) (hu : IsUnit X) (hp : Stable K (X * Y)) : Stable K Y := by
  let V := space (d := d) K
  let F := (LinearMap.mulLeft ℂ X).restrict (p := V) (q := V) (fun _ h => hs.mul h)
  have hF : Function.Injective F := by
    intro A B he
    exact Subtype.ext (hu.mul_left_cancel (congrArg Subtype.val he))
  obtain ⟨V', hv⟩ := LinearMap.injective_iff_surjective.mp hF ⟨X * Y, hp⟩
  have he : V'.val = Y := hu.mul_left_cancel (congrArg Subtype.val hv)
  exact he ▸ (show Stable K V'.val from V'.property)

end Stable

lemma hermitian_shift_unit {H : Matrix ι ι ℂ} (hH : Hᴴ = H) {x : ℝ} (hx : x ≠ 0) :
    IsUnit (H - (Complex.I * (x : ℂ)) • 1) := by
  let Z := H - (Complex.I * (x : ℂ)) • (1 : Matrix ι ι ℂ)
  have hi : Function.Injective (LinearMap.mulLeft ℂ Z) := by
    intro A B he
    let D := A - B
    have hzero : Z * D = 0 := by rw [show D = _ from rfl, Matrix.mul_sub, sub_eq_zero]; exact he
    have ht : (trace (Dᴴ * (H * D))).im = 0 := by
      have h₁ : conj (trace (Dᴴ * (H * D))) = trace (Dᴴ * (H * D)) := by
        rw [← Complex.star_def, ← trace_conjTranspose, conjTranspose_mul, conjTranspose_mul,
          conjTranspose_conjTranspose, hH, Matrix.mul_assoc]
      have h₂ := congrArg Complex.im h₁
      rw [Complex.conj_im] at h₂
      linarith
    have hd := congrArg (fun M : Matrix ι ι ℂ => (trace (Dᴴ * M)).im) hzero
    simp only [Z, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_sub,
      Matrix.mul_smul, trace_sub, trace_smul, smul_eq_mul, trace_zero,
      Complex.sub_im, Complex.zero_im, ht, Complex.mul_im, Complex.mul_re, Complex.I_re,
      Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, one_mul, mul_zero,
      zero_add, sub_zero, ← hn_sq] at hd
    exact sub_eq_zero.mp (hn_eq_zero (sq_eq_zero_iff.mp
      ((mul_eq_zero.mp (by linarith : x * hn D ^ 2 = 0)).resolve_left hx)))
  obtain ⟨V, hv⟩ := LinearMap.injective_iff_surjective.mp hi 1
  exact IsUnit.of_mul_eq_one V hv

lemma flatten_adjoint (X : Matrix d d (Matrix ι ι ℂ)) :
    (flatten X)ᴴ = flatten Xᴴ := by
  ext ⟨a, i⟩ ⟨b, j⟩
  rfl

lemma block_shift_unit {H : Matrix d d (Matrix ι ι ℂ)} (hH : Hᴴ = H)
    {x : ℝ} (hx : x ≠ 0) : IsUnit (H - (Complex.I * (x : ℂ)) • 1) := by
  rw [← MulEquiv.isUnit_map flatten, map_sub, map_smul, map_one]
  exact hermitian_shift_unit (by rw [flatten_adjoint, hH]) hx

lemma recover_factors {K : Submodule ℂ (ι → ℂ)} {X Y : Matrix d d (Matrix ι ι ℂ)}
    {x : ℝ} (hx : x ≠ 0) (hX : Xᴴ = X) (hY : Yᴴ = Y)
    {b : ℂ} (hYY : Y * Y = b • 1)
    (hs : Stable K ((X - (Complex.I * (x : ℂ)) • 1) + Y))
    (hc : Stable K ((X - (Complex.I * (x : ℂ)) • 1) * Y)) :
    Stable K X ∧ Stable K Y := by
  have hu : IsUnit ((X - (Complex.I * (x : ℂ)) • 1) + Y) := by
    rw [sub_add_eq_add_sub]
    exact block_shift_unit (by rw [conjTranspose_add, hX, hY]) hx
  have hy : Stable K Y := by
    apply Stable.cancel hs hu
    rw [Matrix.add_mul, hYY]
    exact hc.add (Stable.one.smul b)
  have ha := (hs.sub hy).add (Stable.one.smul (Complex.I * (x : ℂ)))
  rw [add_sub_cancel_right, sub_add_cancel] at ha
  exact ⟨ha, hy⟩

end Kpz.Profile.Scatter
