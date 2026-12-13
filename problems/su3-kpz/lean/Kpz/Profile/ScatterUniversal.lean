import Kpz.Profile.ScatterMonodromy

/-!
# A real-rapidity interchange without a tensor-product decomposition

Suppose two commuting matrix-unit actions have a common cyclic highest
vector. Center them so that each operator-valued matrix has scalar
square. For any two distinct real rapidities there is a unitary on the
auxiliary space fixing the highest vector and exchanging the product
at every common complex shift. The proof uses the coefficient relations
and the recovery of both factors from their ordered product.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix Kpz.Lax

namespace Kpz.Profile.Scatter

variable {ι d : Type} [Fintype ι] [DecidableEq ι] [Fintype d] [LinearOrder d]
  {X Y : Matrix d d (Matrix ι ι ℂ)} {ξ : ι → ℂ}
  {a b : d → ℝ} {s t : ℝ}

lemma Independent.shift (h : Independent X Y) (x : ℝ) :
    Independent (shiftSpin X x) Y := by
  intro i j k l
  rw [shiftSpin, Matrix.sub_apply, Matrix.smul_apply]
  apply (h i j k l).sub_left
  by_cases he : i = j
  · subst j
    rw [Matrix.one_apply_eq]
    exact (Commute.one_left _).smul_left _
  rw [Matrix.one_apply_ne he, smul_zero]
  exact Commute.zero_left _

lemma twoPoint_adjoint (h : TwoPoint X s) : Xᴴ = X := by
  apply Matrix.ext
  intro i j
  exact h.herm j i

lemma real_extremal (h : Extremal X ξ (fun i => (a i : ℂ))) (hX : Xᴴ = X) :
    Extremal Xᴴ ξ (star (fun i => (a i : ℂ))) := by
  rw [hX, show star (fun i => (a i : ℂ)) = (fun i => (a i : ℂ)) by funext i; simp]
  exact h

lemma shifted_extremal (h : Extremal X ξ (fun i => (a i : ℂ))) (hX : Xᴴ = X) (x : ℝ) :
    Extremal (shiftSpin X x)ᴴ ξ (star (fun i => (a i : ℂ) - Complex.I * (x : ℂ))) := by
  have he := h.shift (-(Complex.I * (x : ℂ)))
  rw [adjoint_shift hX]
  have hr : star (fun i => (a i : ℂ) - Complex.I * (x : ℂ)) =
      (fun i => (a i : ℂ) - -(Complex.I * (x : ℂ))) := by
    funext i
    simp
  rw [hr, ← sub_neg_eq_add, ← neg_smul]
  exact he

lemma pencil_unitary (hx : TwoPoint X s) (hy : TwoPoint Y t)
    (hl : Brackets X X) (hr : Brackets Y Y) (hc : Independent X Y)
    (hξ : star ξ ⬝ᵥ ξ = 1)
    (ha : Extremal X ξ (fun i => (a i : ℂ))) (hb : Extremal Y ξ (fun i => (b i : ℂ)))
    (hcyc : JointCyclic X Y ξ) {x : ℝ} (h : x ≠ 0) :
    ∃ U : unitaryGroup ι ℂ, U.val *ᵥ ξ = ξ ∧
      Intertwines U.val (shiftSpin X x + Y) (Y + shiftSpin X x) ∧
      Intertwines U.val (shiftSpin X x * Y) (Y * shiftSpin X x) := by
  have hX := twoPoint_adjoint hx
  have hY := twoPoint_adjoint hy
  have hc' := hc.shift x
  have hl' : Brackets (shiftSpin X x) (shiftSpin X x) := hl.shift _
  have ha' : Extremal (shiftSpin X x) ξ (fun i => (a i : ℂ) - Complex.I * (x : ℂ)) :=
    ha.shift _
  have hp := pencil_highest hc' hξ ha' hb (shifted_extremal ha hX x) (real_extremal hb hY)
  have hq := pencil_highest hc'.symm hξ hb ha' (real_extremal hb hY) (shifted_extremal ha hX x)
  rw [add_comm (fun i => (b i : ℂ)), mul_comm (fun i => (b i : ℂ))] at hq
  have hm := Pencil.equal_moments (P := pencil (shiftSpin X x) Y)
    (Q := pencil Y (shiftSpin X x))
    (product_RTT hl' hr hc') (product_RTT hr hl' hc'.symm) hp hq
  apply Pencil.paired_unitary hm
  · exact adjoint_entries hX hY hx.square hy.square
      (Pencil.paired_S _ _ _ _) (Pencil.paired_C _ _ _ _)
  exact paired_full h hX hY hy.square hcyc

/-- The unnormalized evaluation factor on a physical space. -/
def spectralFactor (X : Matrix d d (Matrix ι ι ℂ)) (u z : ℂ) :=
  (z + u) • (1 : Matrix d d (Matrix ι ι ℂ)) + Complex.I • X

lemma spectral_shift (X : Matrix d d (Matrix ι ι ℂ)) (u v : ℝ) (z : ℂ) :
    spectralFactor X u z = spectralFactor (shiftSpin X (u - v)) v z := by
  simp only [spectralFactor, shiftSpin, smul_sub, smul_smul, ← mul_assoc, Complex.I_mul_I,
    Complex.ofReal_sub]
  module

lemma spectral_product (X Y : Matrix d d (Matrix ι ι ℂ)) (v z : ℂ) :
    spectralFactor X v z * spectralFactor Y v z =
      ((z + v) ^ 2) • (1 : Matrix d d (Matrix ι ι ℂ)) +
        ((z + v) * Complex.I) • (X + Y) - X * Y := by
  simp only [spectralFactor, Matrix.add_mul, Matrix.mul_add, smul_mul_smul_comm,
    Matrix.one_mul, Matrix.mul_one, Complex.I_mul_I]
  module

/-- A unitary for the full family of common spectral shifts. -/
theorem real_interchange [Nonempty ι] [Nonempty d] (hx : TwoPoint X s) (hy : TwoPoint Y t)
    (hl : Brackets X X) (hr : Brackets Y Y) (hc : Independent X Y)
    (hξ : star ξ ⬝ᵥ ξ = 1)
    (ha : Extremal X ξ (fun i => (a i : ℂ))) (hb : Extremal Y ξ (fun i => (b i : ℂ)))
    (hcyc : JointCyclic X Y ξ) {u v : ℝ} (h : u ≠ v) :
    ∃ U : unitaryGroup ι ℂ, U.val *ᵥ ξ = ξ ∧
      ∀ z : ℂ, Intertwines U.val (spectralFactor X u z * spectralFactor Y v z)
        (spectralFactor Y v z * spectralFactor X u z) := by
  obtain ⟨U, hu, hs, hC⟩ := pencil_unitary hx hy hl hr hc hξ ha hb hcyc (sub_ne_zero.mpr h)
  refine ⟨U, hu, fun z => ?_⟩
  rw [spectral_shift X u v z, spectral_product, spectral_product]
  exact (((Intertwines.one U.val).smul _).add (hs.smul _)).sub hC

end Kpz.Profile.Scatter
