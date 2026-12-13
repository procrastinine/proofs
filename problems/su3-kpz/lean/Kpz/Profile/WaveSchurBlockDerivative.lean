module

public import Kpz.Profile.WaveSchurBands

/-!
# Continuity of the rotation and norm derivative of the shift
-/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory
open scoped Topology
open ContinuousLinearMap
open scoped lp InnerProductSpace ComplexConjugate

namespace Kpz.Profile.Schur.HalfLine

open UniformColour.Certificate.Square.Circle


scoped instance realStar (G : Type*) [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    [CompleteSpace G] : StarModule ℝ (Op G) where
  star_smul r x := by
    rw [star_trivial r,← Complex.coe_smul r x,star_smul,Complex.star_def,Complex.conj_ofReal,
      Complex.coe_smul]

section
variable {G H : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (e : Splitting G H)

private def unitMap (i j : Fin 2) : Op G →L[ℝ] Op H :=
  (((compL ℂ H G H) (e.axis i)) ∘L
    ((compL ℂ H G G).flip (adjoint (e.axis j)))).restrictScalars ℝ

lemma continuous_block {M : ℝ → Blocks (Op G)}
    (hm : ∀ i j, ContinuousOn (fun t => M t i j) (Ici 0)) :
    ContinuousOn (fun t => e.block (M t)) (Ici 0) := by
  change ContinuousOn (fun t => ∑ i, ∑ j, unitMap e i j (M t i j)) _
  exact continuousOn_finsetSum _ (fun i _ => continuousOn_finsetSum _ fun j _ =>
    (unitMap e i j).continuous.comp_continuousOn (hm i j))

lemma derivative_block {M : ℝ → Blocks (Op G)} {A : Blocks (Op G)} {x : ℝ}
    (hm : ∀ i j, HasDerivWithinAt (fun t => M t i j) (A i j) (Ici 0) x) :
    HasDerivWithinAt (fun t => e.block (M t)) (e.block A) (Ici 0) x := by
  change HasDerivWithinAt (fun t => ∑ i, ∑ j, unitMap e i j (M t i j))
    (∑ i, ∑ j, unitMap e i j (A i j)) (Ici 0) x
  exact HasDerivWithinAt.fun_sum (fun i _ => HasDerivWithinAt.fun_sum fun j _ =>
    (unitMap e i j).hasFDerivAt.comp_hasDerivWithinAt x (hm i j))

end

def turn (b : ℝ → ℕ → ℝ) (t : ℝ) :=
  split.block (rotation (uOp b t) (bOp b t) (cOp b t))

def motion (b : ℝ → ℕ → ℝ) (t : ℝ) :=
  split.block (shift (uOp b t) (bOp b t) (cOp b t))

variable {b : ℝ → ℕ → ℝ} (h : ScalarFlow b) {x : ℝ}

local instance : StarModule ℝ (Op Seq) := realStar Seq

include h

lemma turn_skew (hx : 0 ≤ x) : star (turn b x) = -turn b x := by
  rw [turn,← map_star,rotation_star (b_diag h hx).self (c_diag h hx).self,map_neg]

lemma turn_cont : ContinuousOn (turn b) (Ici 0) := by
  apply continuous_block split (M:=fun t => rotation (uOp b t) (bOp b t) (cOp b t))
  have hu := u_cont h
  have hb := b_cont h
  have hc := c_cont h
  have h₁ := continuousOn_const (c:=(1/2:ℝ)) |>.smul
    ((hu.star.mul hu.star).sub (hu.mul hu))
  have h₂ := continuousOn_const (c:=(1/2:ℝ)) |>.smul
    ((((hb.mul hu).sub (hu.mul hc)).sub (hu.star.mul hb)).add (hc.mul hu.star))
  intro i j
  fin_cases i <;> fin_cases j
  · exact h₁
  · exact h₂
  · exact h₂
  · exact h₁

theorem motion_deriv (hx : 0 ≤ x) : HasDerivWithinAt (motion b)
    (bracket (motion b x) (turn b x)) (Ici 0) x := by
  unfold motion turn
  simp only [bracket,← map_mul,← map_sub]
  rw [← bracket,derivative_matrix _ _ _ (b_diag h hx).self (c_diag h hx).self
    (right_square h hx) (left_square h hx) (through h hx) (commute h hx)]
  apply derivative_block
  intro i j
  fin_cases i <;> fin_cases j
  · exact U_deriv h hx
  · exact C_deriv h hx
  · exact (B_deriv h hx).neg.congr_deriv (neg_sub _ _)
  · exact (U_deriv h hx).star

end Kpz.Profile.Schur.HalfLine
