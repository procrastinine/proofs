module

public import Kpz.Profile.WaveSchurIntegral

/-!
# The scaled differential equation in the spectral parameter

Multiplying the finite derivatives by half the grid spacing gives the
derivatives with respect to the tilt. Their two rows involve a difference
quotient of the same coefficients that determine the scalar equation.
-/

@[expose] public section

noncomputable section

open Real Filter Set
open scoped Topology

namespace Kpz.Profile.Schur

open Axis

namespace Mesh

variable (A : Mesh)

def dX (n : ℕ) (t : ℝ) := A.h/2 * deriv (A.X n) t

def dY (n : ℕ) (t : ℝ) := A.h/2 * deriv (A.Y n) t

lemma derivative_X (n : ℕ) (y : ℝ) :
    HasDerivAt (fun u => A.X n (u*A.h/2)) (A.dX n (y*A.h/2)) y := by
  have hd : HasDerivAt (A.X n) (deriv (A.X n) (y*A.h/2)) (y*A.h/2) :=
    ((Axis.differentiable _ _ _ n).1 _).hasDerivAt
  simpa only [one_mul,mul_one,dX,Function.comp_def,mul_comm] using
    hd.comp y (((hasDerivAt_id' y).mul_const A.h).div_const 2)

lemma derivative_Y (n : ℕ) (y : ℝ) :
    HasDerivAt (fun u => A.Y n (u*A.h/2)) (A.dY n (y*A.h/2)) y := by
  have hd : HasDerivAt (A.Y n) (deriv (A.Y n) (y*A.h/2)) (y*A.h/2) :=
    (Axis.derivative_Y _ _ _ _ n).differentiableAt.hasDerivAt
  simpa only [one_mul,mul_one,dY,Function.comp_def,mul_comm] using
    hd.comp y (((hasDerivAt_id' y).mul_const A.h).div_const 2)

private lemma scaled (n : ℕ) (t z w x y : ℝ) (hw : A.L*(z^2+w^2) = perimeter A.L t) :
    A.h/2 * row A.L n (coeff A.L n) (coeff A.L (n+1)) z w x y =
      (A.s n - A.center t + 2*A.q n*A.q (n+1))/2 * x +
        (A.q n*((w^2-1)/A.h) - A.v n) * y := by
  have hh := A.pos
  rw [row,hw,← A.coefficient n,← A.coefficient (n+1),s,center,v]
  field_simp
  linear_combination (2*A.h*A.q n*A.q (n+1)*x +
    2*(A.q n*w^2-A.q (n+1))*y) * A.balance

lemma slope_X (n : ℕ) (t : ℝ) :
    A.dX n t = (A.s n - A.center t + 2*A.q n*A.q (n+1))/2 * A.X n t +
      (A.q n*((exp (-2*t)-1)/A.h) - A.v n) * A.Y n t := by
  unfold dX X Y
  rw [(Axis.spectral Picard.flow A.length_pos.le _ t n).1,
    A.scaled n t _ _ _ _ rfl,neg_mul,exp_neg,two_mul t,exp_add,← sq,inv_pow]

lemma slope_Y (n : ℕ) (t : ℝ) :
    A.dY n t = -((A.s n - A.center t + 2*A.q n*A.q (n+1))/2 * A.Y n t +
      (A.q n*((exp (2*t)-1)/A.h) - A.v n) * A.X n t) := by
  unfold dY X Y
  rw [(Axis.spectral Picard.flow A.length_pos.le _ t n).2,mul_neg,
    A.scaled n t _ _ _ _ (by rw [add_comm]; rfl),two_mul t,exp_add,sq]

lemma alternating (n : ℕ) (t : ℝ) :
    A.first t n = A.dX n t * A.Y n t - A.X n t * A.dY n t := by
  unfold first G dX dY X Y
  ring

end Mesh

namespace Ray

open Zoom
variable {ι : Type*} {A : Zoom ι} {y : ℝ} (B : Ray A y)

lemma diagonal_limit {s : ℝ} {n : ι → ℕ} (hn : A.Track s n) :
    Tendsto (fun i => ((A.grid i).s (n i) - (A.grid i).center (B.t i) +
      2*(A.grid i).q (n i)*(A.grid i).q (n i+1))/2) A.U
      (𝓝 ((s-y^2+2*A.Q s^2)/2)) := by
  have hq := A.limits_q _ _ hn
  have hq' := A.limits_q _ _ hn.next
  rw [sq (A.Q s),← mul_assoc]
  exact ((hn.sub B.center_limit).add ((hq.const_mul 2).mul hq')).div_const 2

lemma forward_limit {s : ℝ} {n : ι → ℕ} (hn : A.Track s n) :
    Tendsto (fun i => (A.grid i).dX (n i) (B.t i)) A.U
      (𝓝 (((s-y^2+2*A.Q s^2)*B.U s - 2*(y*A.Q s + A.D s)*B.V s)/2)) := by
  have he : Tendsto (fun i => (exp (-2*B.t i)-1)/(A.grid i).h) A.U (𝓝 (-y)) :=
    exp_limit (by simpa using B.shrinks.const_mul (-2))
      (by simpa only [Mesh.tilt,neg_mul,neg_div] using B.limit.neg)
  have ho := ((A.limits_q _ _ hn).mul he).sub (A.limits_v _ _ hn)
  simp only [Mesh.slope_X]
  convert! ((B.diagonal_limit hn).mul (B.left_limit _ _ hn)).add
    (ho.mul (B.right_limit _ _ hn)) using 2
  ring

lemma backward_limit {s : ℝ} {n : ι → ℕ} (hn : A.Track s n) :
    Tendsto (fun i => (A.grid i).dY (n i) (B.t i)) A.U
      (𝓝 ((2*(A.D s - y*A.Q s)*B.U s - (s-y^2+2*A.Q s^2)*B.V s)/2)) := by
  have he : Tendsto (fun i => (exp (2*B.t i)-1)/(A.grid i).h) A.U (𝓝 y) :=
    exp_limit (by simpa using B.shrinks.const_mul 2) B.limit
  have ho := ((A.limits_q _ _ hn).mul he).sub (A.limits_v _ _ hn)
  simp only [Mesh.slope_Y]
  convert! (((B.diagonal_limit hn).mul (B.right_limit _ _ hn)).add
    (ho.mul (B.left_limit _ _ hn))).neg using 2
  ring

/-- The alternating derivative of the two limiting coordinates is the
normalized first primitive of their product. -/
theorem primitive_formula (s : ℝ) :
    B.primitive s = (s-y^2+2*A.Q s^2)*B.U s*B.V s - A.D s*(B.U s^2+B.V s^2) +
      y*A.Q s*(B.U s^2-B.V s^2) := by
  have hn := A.atSite_track s
  have hg := B.primitive_limit _ _ hn
  simp only [Mesh.alternating] at hg
  have he := tendsto_nhds_unique hg (((B.forward_limit hn).mul (B.right_limit _ _ hn)).sub
    ((B.left_limit _ _ hn).mul (B.backward_limit hn)))
  rw [he]
  ring

end Ray

end Kpz.Profile.Schur
