import Kpz.Profile.WaveAngleLift
import Kpz.Profile.WavePaired

/-!
# Paired shifts and their continuous arguments

At opposite imaginary shifts the product of the two row values has
modulus one. Relative to the product at zero shift, its continuous
argument is the symmetric difference of the two analytic phase lifts.
Here t is twice the imaginary part of the upper argument.
-/

noncomputable section

open Filter Topology Matrix MeasureTheory ProbabilityTheory Kpz.Lax Kpz.CurrentBound
  Kpz.Rows Kpz.Rows.Gate Kpz.Setting Kpz.Fibre Kpz.Transport Kpz.ZeroMomentum
open scoped InnerProductSpace ComplexConjugate ProbabilityTheory ENNReal

namespace Kpz.Profile.Cut

open Real Set

variable {d : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ}
  {Ω : Type*} [MeasurableSpace Ω] {κ : Kernel ℝ Ω}


open Kpz.LaxFamily Scatter Scatter.RectangleModule

variable {n : ℕ} {S : Kpz.LaxFamily.Setting n d} {hS : IsDefiningSU S}
  {Q : Matrix (Fin d) (Fin d) ℂ}


namespace JointRows
namespace Continuation

variable {J : JointRows hS q Q κ} (A : J.Continuation)


def pairPhase (p : ℝ × Ω) (i : RowIndex d) (u t : ℝ) :=
  A.F p i (upperPoint u t) * A.F p i (conj (upperPoint u t))

def H (p : ℝ × Ω) (i : RowIndex d) (u t : ℝ) :=
  (A.θ p i (upperPoint u t) + A.θ p i (conj (upperPoint u t)) - 2*A.θ p i (u:ℂ)).re

@[simp] theorem H_zero (p : ℝ × Ω) (i : RowIndex d) (u : ℝ) : A.H p i u 0 = 0 := by
  simp [H,upperPoint,two_mul]

@[simp] theorem pairPhase_zero (p : ℝ × Ω) (i : RowIndex d) (u : ℝ) :
    A.pairPhase p i u 0 = A.F p i u ^ 2 := by
  simp [pairPhase,upperPoint,pow_two]

theorem pairPhase_norm (p : ℝ × Ω) (i : RowIndex d) (u : ℝ) {t : ℝ} (ht : |t| < 1) :
    ‖A.pairPhase p i u t‖ = 1 := by
  have h : A.F p i (upperPoint u t) * conj (A.F p i (conj (upperPoint u t))) = 1 :=
    (A.phase i p).reflection _ (upper_mem_strip ht u)
  simpa only [pairPhase,norm_mul,norm_one,norm_star,Complex.norm_conj] using
    congrArg norm h

theorem measurable_H (i : RowIndex d) (u t : ℝ) :
    Measurable (fun p => A.H p i u t) := by
  have h (w : ℂ) : Measurable (fun p => A.θ p i w) := by
    have hm : Measurable (fun p : ℝ × Ω => (p,(i,w))) := measurable_prodMk_right
    let g : (ℝ × Ω) × (RowIndex d × ℂ) → ℂ := fun p => A.θ p.1 p.2.1 p.2.2
    have hg : Measurable g := A.measurable_θ
    have hi : Measurable (fun p : ℝ × Ω => g (p,(i,w))) := hg.comp hm
    exact hi
  exact (((h (upperPoint u t)).add (h (conj (upperPoint u t)))).sub
    ((measurable_const (a := (2:ℂ))).mul (h u))).re

theorem continuous_H (p : ℝ × Ω) (i : RowIndex d) (u : ℝ) {T : ℝ} (hT : T < 1) :
    ContinuousOn (A.H p i u) (Icc 0 T) := by
  have hc : ContinuousOn (A.θ p i) strip := (A.phase i p).lift.continuousOn
  have he : Continuous (upperPoint u) := by unfold upperPoint; fun_prop
  have hs (t : ℝ) (ht : t ∈ Icc 0 T) : |t| < 1 :=
    (abs_of_nonneg ht.1).trans_lt (ht.2.trans_lt hT)
  have h₁ := hc.comp (he.continuousOn (s := Icc 0 T))
    (fun t ht => upper_mem_strip (hs t ht) u)
  have h₂ := hc.comp ((continuous_star.comp he).continuousOn (s := Icc 0 T))
    (fun t ht => lower_mem_strip (hs t ht) u)
  exact Complex.continuous_re.comp_continuousOn
    ((h₁.add h₂).sub (continuousOn_const (c := 2*A.θ p i u)))

theorem pairPhase_eq (p : ℝ × Ω) (i : RowIndex d) (u : ℝ) {t : ℝ} (ht : |t| < 1) :
    A.pairPhase p i u t = Angle.unit (A.H p i u t) * A.F p i u ^ 2 := by
  let w := A.θ p i (upperPoint u t) + A.θ p i (conj (upperPoint u t)) - 2*A.θ p i (u:ℂ)
  have he : A.pairPhase p i u t = Complex.exp (Complex.I * w) * A.F p i u ^ 2 := by
    have h (z : ℂ) (hz : z ∈ strip) : Complex.exp (Complex.I * A.θ p i z) = A.F p i z :=
      (A.phase i p).exponential z hz
    rw [pairPhase,← h _ (upper_mem_strip ht u),← h _ (lower_mem_strip ht u),
      ← h _ (strip_real u),sq,← Complex.exp_add,← Complex.exp_add,← Complex.exp_add]
    congr 1
    unfold w
    ring
  have hw := A.pairPhase_norm p i u ht
  rw [he,norm_mul,norm_pow,A.unit,one_pow,mul_one,Complex.norm_exp,
    Real.exp_eq_one_iff,Complex.mul_re,Complex.I_re,Complex.I_im] at hw
  have h : w = ((A.H p i u t : ℝ) : ℂ) := by
    change w = ((w.re:ℝ):ℂ)
    apply Complex.ext
    · simp
    · simp; linarith
  rw [he,h,mul_comm Complex.I]
  rfl

theorem chord_norm (p : ℝ × Ω) (i : RowIndex d) (u : ℝ) {x y : ℝ}
    (hx : |x| < 1) (hy : |y| < 1) :
    ‖A.pairPhase p i u y - A.pairPhase p i u x‖ =
      ‖Angle.unit (A.H p i u y) - Angle.unit (A.H p i u x)‖ := by
  rw [A.pairPhase_eq p i u hx,A.pairPhase_eq p i u hy,← sub_mul,norm_mul,norm_pow,A.unit,
    one_pow,mul_one]

end Continuation
end JointRows
end Kpz.Profile.Cut
