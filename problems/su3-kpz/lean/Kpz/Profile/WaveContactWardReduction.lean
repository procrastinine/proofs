import Kpz.Profile.WaveContactWardFlip

/-!
# The reduction inequality on the site

The map sending a matrix to its trace times the identity minus
its transpose is a sum of conjugations by antisymmetric matrix
units. Applied to a Gram matrix, the formula gives a comparison
of ordinary traces with no dimension loss.
-/

noncomputable section

open Matrix Finset Kpz.CurrentBound

namespace Kpz.Profile.Scatter.Ward

open Recovery

variable {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ}
  {Z R : Tensor ι d} {J : ℝ}


private def e (i j : Fin d) : Tensor ι d := single i j 1

private lemma e_pair (A : Tensor ι d) :
    (∑ i, ∑ j, e i j * A * e j i) = scalar (Fin d) (trace A) := by
  ext k l : 1
  simp only [e,Matrix.sum_apply,unit_right,unit_left,scalar_apply,diagonal_apply]
  by_cases h : k=l
  · subst l
    simp [trace]
  simp [h]

private lemma e_twist (A : Tensor ι d) :
    (∑ i, ∑ j, e i j * A * e i j) = Aᵀ := by
  ext k l : 1
  simp only [e,Matrix.sum_apply,unit_right,unit_left,transpose_apply]
  simp

private def turn (i j : Fin d) : Tensor ι d := e i j - e j i

private lemma turn_identity (A : Tensor ι d) :
    (∑ i, ∑ j, (turn i j)ᴴ * A * turn i j) =
      (scalar (Fin d) (trace A)-Aᵀ)+(scalar (Fin d) (trace A)-Aᵀ) := by
  have he (i j : Fin d) : (e (ι:=ι) i j)ᴴ = e j i := by simp [e]
  simp only [turn,conjTranspose_sub,he,Matrix.sub_mul,Matrix.mul_sub,sum_sub_distrib,
    e_pair,e_twist]
  rw [sum_comm (f := fun i j => e j i * A * e i j),
    sum_comm (f := fun i j => e j i * A * e j i),e_pair,e_twist]
  abel

variable [Nonempty ι] [NeZero d]

lemma trace_flat (A : Tensor ι d) : trace (flatten A) = trace (trace A) := by
  rw [Gap.flatten_trace]
  simp only [trace,diag_apply,Matrix.sum_apply]
  rw [sum_comm]

lemma trace_interchange (A B : Tensor ι d) :
    trace (trace (A*B)) = trace (trace (B*A)) := by
  rw [← trace_flat,← trace_flat,map_mul,map_mul,trace_mul_comm]

lemma trace_gram (A : Tensor ι d) :
    (trace (trace (Aᴴ*A))).re = hn (flatten A)^2 := by
  rw [← trace_flat,map_mul,← flatten_adjoint,hn_sq]

lemma reduction (X R : Tensor ι d) :
    (trace (trace (((Xᴴ*X)ᵀ)*(R*Rᴴ)))).re ≤
      (trace (trace (Xᴴ*X) * trace (R*Rᴴ))).re := by
  have hp (i j : Fin d) :
      0 ≤ (trace (trace (((turn i j)ᴴ*(Xᴴ*X)*turn i j)*(R*Rᴴ)))).re := by
    rw [← Matrix.mul_assoc,trace_interchange]
    have he : Rᴴ*((turn i j)ᴴ*(Xᴴ*X)*turn i j*R) =
        (X*turn i j*R)ᴴ*(X*turn i j*R) := by
      simp only [conjTranspose_mul,Matrix.mul_assoc]
    rw [he,trace_gram]
    exact sq_nonneg _
  have he : 0 ≤ (trace (trace ((∑ i, ∑ j, (turn i j)ᴴ * (Xᴴ*X) * turn i j)*(R*Rᴴ)))).re := by
    simp only [Matrix.sum_mul,trace_sum,Complex.re_sum]
    exact sum_nonneg fun i _ => sum_nonneg fun j _ => hp i j
  rw [turn_identity,Matrix.add_mul,Matrix.sub_mul] at he
  simp only [trace_add,trace_sub,trace_scalar_mul,Complex.add_re,Complex.sub_re] at he
  linarith only [he]

end Kpz.Profile.Scatter.Ward
