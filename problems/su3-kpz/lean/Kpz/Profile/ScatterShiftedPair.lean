import Kpz.Profile.ScatterMixedGram

/-!
# Interchanging the shifts on identical highest weights

The two pencils have the same scalar highest-weight data, since both
auxiliary actions have the same highest weight. The adjoint of either
constant coefficient is a polynomial in the two coefficients of the
opposite pencil at the conjugate parameter.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix Kpz.Lax

namespace Kpz.Profile.Scatter

variable {ι d : Type} [Fintype ι] [DecidableEq ι] [Fintype d] [LinearOrder d]
  {X Y : Matrix d d (Matrix ι ι ℂ)} {ξ : ι → ℂ} {b : d → ℝ} {r : ℂ}

def frontPencil (X Y : Matrix d d (Matrix ι ι ℂ)) (t : ℂ) := pencil (X + t • 1) Y
def backPencil (X Y : Matrix d d (Matrix ι ι ℂ)) (t : ℂ) := pencil X (Y + t • 1)

def shiftGraph (X Y : Matrix d d (Matrix ι ι ℂ)) (ξ : ι → ℂ) (t : ℂ) :=
  (frontPencil X Y t).paired (backPencil X Y t) ξ ξ

lemma Independent.add_scalar (h : Independent X Y) (t : ℂ) :
    Independent (X + t • 1) Y := by
  intro i j k l
  rw [Matrix.add_apply, Matrix.smul_apply]
  apply (h i j k l).add_left
  by_cases he : i = j
  · subst j
    rw [Matrix.one_apply_eq]
    exact (Commute.one_left _).smul_left _
  rw [Matrix.one_apply_ne he, smul_zero]
  exact Commute.zero_left _

lemma Brackets.add_scalar (h : Brackets X X) (t : ℂ) :
    Brackets (X + t • 1) (X + t • 1) := by
  simpa only [neg_smul, sub_neg_eq_add] using h.shift (-t)

lemma Extremal.add_scalar {b : d → ℂ} (h : Extremal X ξ b) (t : ℂ) :
    Extremal (X + t • 1) ξ (fun i => b i + t) := by
  simpa only [neg_smul, sub_neg_eq_add] using h.shift (-t)

lemma Extremal.add_scalar_adjoint {b : d → ℂ} (h : Extremal Xᴴ ξ (star b)) (t : ℂ) :
    Extremal (X + t • 1)ᴴ ξ (star (fun i => b i + t)) := by
  rw [conjTranspose_add, conjTranspose_smul, conjTranspose_one]
  have he : star (fun i => b i + t) = (fun i => star b i + star t) := by
    funext i
    simp
  rw [he]
  exact h.add_scalar _

lemma shift_weight_moments (hx : Xᴴ = X) (hy : Yᴴ = Y)
    (hl : Brackets X X) (hr : Brackets Y Y) (hc : Independent X Y)
    (hξ : star ξ ⬝ᵥ ξ = 1)
    (ha : Extremal X ξ (fun i => (b i : ℂ))) (hb : Extremal Y ξ (fun i => (b i : ℂ)))
    (t : ℂ) (w : List (Letter d)) :
    vectorState ξ ((frontPencil X Y t).word w) =
      vectorState ξ ((backPencil X Y t).word w) := by
  have hp := pencil_highest (hc.add_scalar t) hξ (ha.add_scalar t) hb
    ((real_extremal ha hx).add_scalar_adjoint t) (real_extremal hb hy)
  have hq := pencil_highest (hc.symm.add_scalar t).symm hξ ha (hb.add_scalar t)
    (real_extremal ha hx) ((real_extremal hb hy).add_scalar_adjoint t)
  rw [add_comm (fun i => (b i : ℂ)), mul_comm (fun i => (b i : ℂ))] at hq
  exact Pencil.equal_moments (P := frontPencil X Y t) (Q := backPencil X Y t)
    (product_RTT (hl.add_scalar t) hr (hc.add_scalar t))
    (product_RTT hl (hr.add_scalar t) (hc.symm.add_scalar t).symm) hp hq w

lemma shiftGraph_S (X Y : Matrix d d (Matrix ι ι ℂ)) (ξ : ι → ℂ) (t : ℂ) :
    RelatesBlocks (shiftGraph X Y ξ t) (X + Y) (X + Y) := by
  have hs : RelatesBlocks (shiftGraph X Y ξ t) (X + t • 1 + Y) (X + (Y + t • 1)) :=
    Pencil.paired_S (frontPencil X Y t) (backPencil X Y t) ξ ξ
  rw [add_right_comm X (t • 1) Y, ← add_assoc] at hs
  have he := hs.sub (RelatesBlocks.one.smul t)
  rwa [add_sub_cancel_right] at he

lemma shiftGraph_C (X Y : Matrix d d (Matrix ι ι ℂ)) (ξ : ι → ℂ) (t : ℂ) :
    RelatesBlocks (shiftGraph X Y ξ t) ((X + t • 1) * Y) (X * (Y + t • 1)) :=
  Pencil.paired_C _ _ _ _

lemma shift_adjoint (hx : Xᴴ = X) (hy : Yᴴ = Y)
    (hxx : X * X = r • 1) (hyy : Y * Y = r • 1) (t : ℂ) (ξ : ι → ℂ) :
    ∀ x, Related (shiftGraph X Y ξ (star t))
      ((backPencil X Y t).entry x)ᴴ ((frontPencil X Y t).entry x)ᴴ := by
  have hs := shiftGraph_S X Y ξ (star t)
  have hc := shiftGraph_C X Y ξ (star t)
  rintro ⟨m, i, j⟩
  cases m
  · have he : RelatesBlocks (shiftGraph X Y ξ (star t))
        (X + (Y + t • 1))ᴴ ((X + t • 1) + Y)ᴴ := by
      simp only [conjTranspose_add, conjTranspose_smul, conjTranspose_one, hx, hy]
      rw [← add_assoc, add_right_comm X (star t • 1) Y]
      exact hs.add (RelatesBlocks.one.smul _)
    exact he j i
  have h := (((hs.mul hs).sub (RelatesBlocks.one.smul (r + r))).add (hs.smul (star t))).sub hc
  have he : RelatesBlocks (shiftGraph X Y ξ (star t))
      (X * (Y + t • 1))ᴴ ((X + t • 1) * Y)ᴴ := by
    simp only [conjTranspose_mul, conjTranspose_add, conjTranspose_smul, conjTranspose_one, hx, hy]
    convert h using 1 <;>
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.one_mul, Matrix.mul_one, hxx, hyy, smul_add, add_smul] <;> abel
  exact he j i

lemma shift_full (hyy : Y * Y = r • 1) (hcyc : JointCyclic X Y ξ)
    {t : ℂ} (hu : IsUnit (X + Y + t • 1)) : FullDomain (shiftGraph X Y ξ t) := by
  have hs := (shiftGraph_S X Y ξ t).stable
  have hc := (shiftGraph_C X Y ξ t).stable
  have hY : Stable (domain (shiftGraph X Y ξ t)) Y := by
    apply Stable.cancel (hs.add (Stable.one.smul t)) hu
    rw [add_right_comm X Y, Matrix.add_mul, hyy]
    exact hc.add (Stable.one.smul _)
  have hX := hs.sub hY
  rw [add_sub_cancel_right] at hX
  have h₀ : ξ ∈ domain (shiftGraph X Y ξ t) :=
    mem_domain.mpr ⟨_, Pencil.paired_vector _ _ _ _⟩
  exact fun v => mem_domain.mp (hcyc _ h₀ hX hY v)

end Kpz.Profile.Scatter
