import Kpz.Profile.ScatterWardResolvent
import Kpz.Profile.ScatterPairCharge

/-!
# The sum and difference of two rectangular actions

The relative brackets and the two quadratic identities follow from
independence of the actions. For two heights that agree, the trace of
the relative spin is proportional to the difference of the widths.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix Finset Kpz.CurrentBound

namespace Kpz.Profile.Scatter.Ward

open RectangleModule

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  [Fintype κ] [DecidableEq κ] [Nonempty κ] {d a s t : ℕ} [NeZero d]
  {A B : Tensor ι d} {r b y : ℝ}

lemma relative_pair (hA : TwoPoint A r) (hB : TwoPoint B b)
    (hl : Brackets A A) (hr : Brackets B B) (hi : Independent A B)
    (hy : trace (A - B) = (y:ℂ) • 1) :
    Pair (A+B) (A-B) ((2 * (r^2+b^2) : ℝ) : ℂ) ((r^2-b^2 : ℝ) : ℂ) y := by
  have hs : Brackets (A+B) B := by
    rw [add_comm]
    exact product_bracket_left hr hi.symm
  refine ⟨product_linear hl hr hi, (product_bracket_left hl hi).sub hs, ?_, ?_, ?_, hy⟩
  · intro i j k l
    have he := congrArg₂ (· + ·) (hl i j k l) (hr i j k l)
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.sub_mul, Matrix.mul_sub,
      (hi i j k l).eq, (hi k l i j).eq]
    split_ifs at * <;> exact (by abel : _ = _) |>.trans (he.trans (by abel))
  · simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.add_mul, Matrix.mul_add,
      hA.square, hB.square]
    push_cast
    module
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.add_mul, Matrix.mul_add,
    hA.square, hB.square]
  push_cast
  module

def relativeScalar (d a s t : ℕ) : ℝ := ((s:ℝ)-t) * (a-(d:ℝ)/2)

lemma centered_trace (R : RectangleModule ι d a s) (ha : a ≤ d) :
    trace R.centered = ((a:ℂ)*s - ((s:ℂ)-a)/2*d) • 1 := by
  have he : trace R.X = ((a:ℂ)*s) • 1 := R.sum_diagonal ha
  rw [centered, trace_sub, he, trace_smul, trace_one, Fintype.card_fin,
    show (d : Matrix ι ι ℂ) = (d:ℂ) • 1 by
      rw [Nat.cast_smul_eq_nsmul, nsmul_eq_mul, Matrix.mul_one], smul_smul, sub_smul]

lemma lift_trace (f : Matrix ι ι ℂ →ₐ[ℂ] Matrix κ κ ℂ) (X : Tensor ι d) :
    trace (f.mapMatrix X) = f (trace X) := by
  simp only [trace, diag_apply, map_sum]
  rfl

def relative (R : RectangleModule ι d a s) (S : RectangleModule κ d a t) :=
  (auxHom ι κ).mapMatrix R.centered - (siteHom ι κ).mapMatrix S.centered

lemma rectangular_pair (R : RectangleModule ι d a s) (S : RectangleModule κ d a t)
    (ha : a < d) :
    Pair (diagonalAction R.centered S.centered) (relative R S)
      ((2 * (halfWidth a s ^ 2 + halfWidth a t ^ 2) : ℝ) : ℂ)
      ((halfWidth a s ^ 2 - halfWidth a t ^ 2 : ℝ) : ℂ) (relativeScalar d a s t) := by
  refine relative_pair (extend_quadratic (R.centered_quadratic ha.le) _ conjTranspose_auxHom)
    (extend_quadratic (S.centered_quadratic ha.le) _ conjTranspose_siteHom)
    ((R.evaluation ha.le).bracket.extend _) ((S.evaluation ha.le).bracket.extend _)
    (fun i j k l => aux_site_comm (R.centered i j) (S.centered k l)) ?_
  rw [trace_sub, lift_trace, lift_trace, centered_trace R ha.le, centered_trace S ha.le,
    map_smul, map_smul, map_one, map_one, relativeScalar]
  push_cast
  module

lemma relativeScalar_le (ha : a < d) (ht : s ≤ t) (h₁ : t ≤ s+1) :
    |relativeScalar d a s t| ≤ d := by
  have h₀ : (a:ℝ) ≤ d := by exact_mod_cast ha.le
  have h₂ : (s:ℝ) ≤ t := by exact_mod_cast ht
  have h₃ : (t:ℝ) ≤ s+1 := by exact_mod_cast h₁
  rw [relativeScalar, abs_mul]
  exact (mul_le_mul (abs_le.mpr ⟨by linarith, by linarith⟩ : |(s:ℝ)-t| ≤ 1)
    (abs_le.mpr ⟨by linarith [Nat.cast_nonneg (α := ℝ) a], by linarith⟩)
    (abs_nonneg _) zero_le_one).trans_eq (one_mul _)

end Kpz.Profile.Scatter.Ward
