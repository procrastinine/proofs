import Kpz.Profile.ScatterGaugeInsert
import Kpz.Profile.CoherentFrame

/-!
# A mixed trace with two connections

The two observations use different frames. Their common rotation
drops out of the trace, leaving a single commutator with the relative
rotation. A second moment of that rotation and fourth moments of the
two observations suffice to estimate this term.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology

namespace Kpz.Profile.Gauge
open Coherent

variable {E Ω : Type} [NormedRing E] [NormedAlgebra ℝ E]
  [TopologicalSpace Ω] [MeasurableSpace Ω] [CompactSpace Ω] [OpensMeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ]

def Cyclic (T : E →L[ℝ] ℝ) : Prop := ∀ x y, T (x*y) = T (y*x)
def mixed (μ : Measure Ω) (T : E →L[ℝ] ℝ) (X Y : ℝ → Ω → E) (s : ℝ) :=
  ∫ z, T (X s z * Y s z) ∂μ

variable {T : E →L[ℝ] ℝ}

lemma Cyclic.cancel (ht : Cyclic T) (x y z : E) :
    T (turn x z * y + x * turn y z) = 0 := by
  rw [show turn x z * y + x * turn y z = (x*y)*z - z*(x*y) by
    unfold turn;noncomm_ring,map_sub,ht (x*y) z,sub_self]

def remainder (T : E →L[ℝ] ℝ) (x y e f H : E) :=
  T (e*y) + T (x*f) + T (x*turn y H)

lemma Cyclic.derivative (ht : Cyclic T)
    {X Y : ℝ → E} {s R : ℝ} {x' y' e f M H : E}
    (hx : HasDerivAt X (turn (X s) M + R⁻¹ • e + R • x') s)
    (hy : HasDerivAt Y (turn (Y s) (M+R⁻¹ • H) + R⁻¹ • f + R • y') s) :
    HasDerivAt (fun t => T (X t*Y t))
      (R * (T (x'*Y s) + T (X s*y')) + R⁻¹ * remainder T (X s) (Y s) e f H) s := by
  have h := T.hasFDerivAt.comp_hasDerivAt s (hx.mul hy)
  have hc := ht.cancel (X s) (Y s) M
  rw [map_add] at hc
  convert h using 1 <;> try rfl
  simp only [remainder,turn_add_right,turn_smul_right,add_mul,mul_add,smul_mul_assoc,
    mul_smul_comm,map_smul,map_add,smul_eq_mul]
  linear_combination -hc

private lemma pair_bound (T : E →L[ℝ] ℝ) (x y : E) :
    |T (x*y)| ≤ ‖T‖*(1+‖x‖^4+‖y‖^4) := by
  rw [←Real.norm_eq_abs]
  refine (T.le_opNorm _).trans (mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans ?_)
    (norm_nonneg _))
  nlinarith [sq_nonneg (‖x‖-‖y‖),sq_nonneg (‖x‖^2-1),sq_nonneg (‖y‖^2-1),
    sq_nonneg (‖x‖^2),sq_nonneg (‖y‖^2)]

private lemma triple_bound (T : E →L[ℝ] ℝ) (x y H : E) :
    |T (x*turn y H)| ≤ ‖T‖*(‖x‖^4+‖y‖^4+‖H‖^2) := by
  rw [←Real.norm_eq_abs]
  refine (T.le_opNorm _).trans (mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans ?_)
    (norm_nonneg _))
  apply (mul_le_mul_of_nonneg_left (turn_bound _ _) (norm_nonneg _)).trans
  nlinarith [sq_nonneg (‖x‖*‖y‖-‖H‖),sq_nonneg (‖x‖^2-‖y‖^2),
    sq_nonneg (‖x‖*‖y‖)]

lemma remainder_bound (T : E →L[ℝ] ℝ) (x y e f H : E) :
    |remainder T x y e f H| ≤ ‖T‖*(2+2*‖x‖^4+2*‖y‖^4+‖e‖^4+‖f‖^4+‖H‖^2) := by
  refine (abs_add_le _ _).trans (le_trans (add_le_add ((abs_add_le _ _).trans
    (add_le_add (pair_bound T e y) (pair_bound T x f))) (triple_bound T x y H)) ?_)
  exact le_of_eq (by ring)

lemma average_pair {X Y : Ω → E} (T : E →L[ℝ] ℝ) (hx : Continuous X) (hy : Continuous Y) :
    |∫ z, T (X z * Y z) ∂μ| ≤ ‖T‖*(1+(∫ z, ‖X z‖^4 ∂μ)+(∫ z, ‖Y z‖^4 ∂μ)) := by
  have hi := integrable_cont (ν := μ) (hx.norm.pow 4)
  have hj := integrable_cont (ν := μ) (hy.norm.pow 4)
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le ((((integrable_const (1:ℝ)).add hi).add hj).const_mul ‖T‖)
    (.of_forall (fun z => (Real.norm_eq_abs _).le.trans (pair_bound T _ _)))).trans_eq ?_
  rw [integral_const_mul,integral_add' ((integrable_const _).add hi) hj,
    integral_add' (integrable_const _) hi]
  simp

lemma average_remainder {X Y A B H : Ω → E} (T : E →L[ℝ] ℝ)
    (hx : Continuous X) (hy : Continuous Y) (ha : Continuous A) (hb : Continuous B)
    (hh : Continuous H) :
    |∫ z, remainder T (X z) (Y z) (A z) (B z) (H z) ∂μ| ≤
      ‖T‖*(2+2*(∫ z, ‖X z‖^4 ∂μ)+2*(∫ z, ‖Y z‖^4 ∂μ)+(∫ z, ‖A z‖^4 ∂μ)+
        (∫ z, ‖B z‖^4 ∂μ)+(∫ z, ‖H z‖^2 ∂μ)) := by
  have h₁ := (integrable_cont (ν := μ) (hx.norm.pow 4)).const_mul 2
  have h₂ := (integrable_cont (ν := μ) (hy.norm.pow 4)).const_mul 2
  have h₃ := integrable_cont (ν := μ) (ha.norm.pow 4)
  have h₄ := integrable_cont (ν := μ) (hb.norm.pow 4)
  have h₅ := integrable_cont (ν := μ) (hh.norm.pow 2)
  have hi := (((((integrable_const (2:ℝ)).add h₁).add h₂).add h₃).add h₄).add h₅
  rw [←Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (hi.const_mul ‖T‖)
    (.of_forall fun z => (Real.norm_eq_abs _).le.trans (remainder_bound T _ _ _ _ _))).trans_eq ?_
  rw [integral_const_mul,
    integral_add' (((((integrable_const _).add h₁).add h₂).add h₃).add h₄) h₅,
    integral_add' ((((integrable_const _).add h₁).add h₂).add h₃) h₄,
    integral_add' (((integrable_const _).add h₁).add h₂) h₃,
    integral_add' ((integrable_const _).add h₁) h₂,
    integral_add' (integrable_const _) h₁,integral_const_mul,integral_const_mul]
  simp

end Kpz.Profile.Gauge
