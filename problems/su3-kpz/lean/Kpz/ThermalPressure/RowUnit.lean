import Kpz.ThermalPressure.RowFlux
import Kpz.ThermalPressure.ProbeIncrement

/-!
# The first and second errors in a product of two unit phases
-/

noncomputable section

open Real Filter MeasureTheory Kpz.Profile Kpz.Profile.Cut Kpz.Profile.Scatter.Cell
open scoped Topology BigOperators

open Kpz.ThermalState.Fusion

namespace Kpz.ThermalPressure

variable {d n : ℕ} {i : RowIndex d} {z : ℂ}


namespace RowSum

variable {M : ℝ} {C : Cutoff} {i j : RowIndex d}

open scoped ComplexConjugate
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {a b c : Ω → ℂ} {L K : ℝ}

/-- Pointwise almost-sure statements are made on a common choice of phase
versions. These estimates do not require a Markov normalization. -/
structure UnitPhase (a : Ω → ℂ) : Prop where
  measurable : Measurable a
  norm : ∀ w, ‖a w‖ = 1

def entry (μ : Measure Ω) (Z : Jet.Test Ω) (a : Ω → ℂ) :=
  ∫ w, Z.z w * (a w).im ∂μ

def wedge (μ : Measure Ω) (Z : Jet.Test Ω) (a b : Ω → ℂ) :=
  entry μ Z (fun w => conj (a w)*b w) - (entry μ Z b - entry μ Z a)

lemma entry_one (μ : Measure Ω) (Z : Jet.Test Ω) : entry μ Z 1 = 0 := by simp [entry]

lemma wedge_one (μ : Measure Ω) (Z : Jet.Test Ω) (a : Ω → ℂ) :
    wedge μ Z a 1 = 0 := by simp [wedge,entry,integral_neg]

lemma wedge_swap (μ : Measure Ω) (Z : Jet.Test Ω) (a b : Ω → ℂ) :
    wedge μ Z a b = -wedge μ Z b a := by
  have he : (fun w => conj (a w)*b w) = (fun w => conj (conj (b w)*a w)) := by
    funext w
    simp [mul_comm]
  unfold wedge
  rw [he]
  simp only [entry,Complex.conj_im,mul_neg,integral_neg]
  ring

namespace UnitPhase

lemma one : UnitPhase (1 : Ω → ℂ) := ⟨measurable_const,fun _ => norm_one⟩

lemma rotate (h : UnitPhase a) (k : UnitPhase b) :
    UnitPhase (fun w => conj (a w) * b w) :=
  ⟨(Complex.continuous_conj.measurable.comp h.measurable).mul k.measurable,
    fun w => by rw [norm_mul,Complex.norm_conj,h.norm,k.norm,one_mul]⟩

lemma product (h : UnitPhase a) (k : UnitPhase b) : UnitPhase (fun w => a w * b w) :=
  ⟨h.measurable.mul k.measurable,fun w => by rw [norm_mul,h.norm,k.norm,one_mul]⟩

lemma probe (h : UnitPhase a) (Z : Jet.Test Ω) :
    Integrable (fun w => Z.z w * (a w).im) μ := by
  refine Z.integrable ((integrable_const (1:ℝ)).mono' h.measurable.im.aestronglyMeasurable
    (.of_forall fun w => ?_))
  rw [Real.norm_eq_abs]
  exact (Complex.abs_im_le_norm _).trans_eq (h.norm w)

lemma entry_bound (h : UnitPhase a) (Z : Jet.Test Ω) :
    |entry μ Z a| ≤ μ.real Set.univ := by
  rw [entry,←Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (integrable_const (1:ℝ))
    (.of_forall fun w => ?_)).trans_eq ?_
  · rw [Real.norm_eq_abs,abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (Z.bound _)).trans
      ((Complex.abs_im_le_norm _).trans_eq (h.norm w))
  rw [integral_const,smul_eq_mul,mul_one]

lemma wedge_bound (h : UnitPhase a) (k : UnitPhase b) (Z : Jet.Test Ω)
    (ha : SquareBound μ (fun w => 1-a w) L) (hb : SquareBound μ (fun w => b w-a w) K) :
    |wedge μ Z a b| ≤ L*K := by
  have he := ha.tested hb (v:=fun w => (conj (a w)*b w).im - ((b w).im-(a w).im)) Z
  have hh (w : Ω) : |(conj (a w)*b w).im - ((b w).im-(a w).im)| ≤
      ‖1-a w‖*‖b w-a w‖ := by
    rw [show (conj (a w)*b w).im - ((b w).im-(a w).im) =
      (conj (1-a w) * (a w-b w)).im by simp [Complex.mul_im];ring]
    refine (Complex.abs_im_le_norm _).trans_eq ?_
    rw [norm_mul,Complex.norm_conj,norm_sub_rev (a w)]
  specialize he hh
  unfold wedge entry
  have hi := k.probe (μ:=μ) Z
  have hj := h.probe (μ:=μ) Z
  rw [←integral_sub hi hj]
  have hi' : Integrable (fun w => Z.z w * (b w).im - Z.z w * (a w).im) μ := hi.sub hj
  rw [←integral_sub ((h.rotate k).probe Z) hi']
  simpa only [mul_sub] using he

lemma pair_bound (h : UnitPhase a) (k : UnitPhase b) (l : UnitPhase c) (Z : Jet.Test Ω)
    (hb : SquareBound μ (fun w => b w-a w) L) (hc : SquareBound μ (fun w => c w-a w) K) :
    |entry μ Z (fun w => conj (a w)^2 * (b w*c w)) -
      (entry μ Z (fun w => conj (a w)*b w) + entry μ Z (fun w => conj (a w)*c w))| ≤ L*K := by
  have hu := h.rotate k
  have hv := h.rotate l
  have hh (w : Ω) : |(conj (a w)*b w * (conj (a w)*c w)).im -
      ((conj (a w)*b w).im + (conj (a w)*c w).im)| ≤ ‖b w-a w‖*‖c w-a w‖ := by
    have ha : conj (a w)*a w = 1 := by
      rw [mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq,h.norm];simp
    have he (x : ℂ) : conj (a w)*x - 1 = conj (a w)*(x-a w) := by rw [mul_sub,ha]
    have hi (x y : ℂ) : (x*y).im-(x.im+y.im) = ((x-1)*(y-1)).im := by
      simp [Complex.mul_im];ring
    rw [hi,he,he]
    refine (Complex.abs_im_le_norm _).trans_eq ?_
    rw [norm_mul,norm_mul,norm_mul,Complex.norm_conj,h.norm,one_mul,one_mul]
  have he := hb.tested hc (v:=fun w => (conj (a w)*b w * (conj (a w)*c w)).im -
    ((conj (a w)*b w).im + (conj (a w)*c w).im)) Z hh
  have hp := (hu.product hv).probe (μ:=μ) Z
  have hi := hu.probe (μ:=μ) Z
  have hj := hv.probe (μ:=μ) Z
  simp only [mul_sub,mul_add] at he
  have hm : Integrable (fun w => Z.z w * (conj (a w)*b w).im +
    Z.z w * (conj (a w)*c w).im) μ := hi.add hj
  rw [integral_sub hp hm,integral_add hi hj] at he
  rw [show (fun w => conj (a w)^2 * (b w*c w)) =
          (fun w => conj (a w)*b w * (conj (a w)*c w)) by funext;ring]
  exact he

end UnitPhase

end RowSum

end Kpz.ThermalPressure
