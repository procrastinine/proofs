import Kpz.Headline.TraceLines
import Kpz.Headline.TraceProducts

/-!
# The two-row kernel for lines

For the class of height one, the signed product with one forward and
one reverse factor can be evaluated using two independent incoming
lines. Its cost is a square on the two-line space for every pair of
distinct rapidities.
-/

noncomputable section

open Real Matrix MeasureTheory Filter Set
open scoped Topology Matrix.Norms.L2Operator ComplexConjugate

namespace Kpz.Headline.Static

open Kpz.Profile Kpz.Profile.Scatter Kpz.Profile.Scatter.Cell Kpz.Profile.PhaseWord
open Kpz.Profile.UniformColour

variable {d : ℕ} [NeZero d]

def lineError (Q : Matrix (Fin d) (Fin d) ℂ) (a b : RowLabel)
    (p : Plane (Fin d) × Plane (Fin d)) :=
  (a.r*(trace (Q*(exchange a b p.1.val p.2.val).1)).re - b.r*(trace (Q*p.2.val)).re)^2

lemma lineError_continuous (Q : Matrix (Fin d) (Fin d) ℂ)
    (a b : RowLabel) (hne : a.v ≠ b.v) : Continuous (lineError Q a b) := by
  have h := (continuous_exchangePair (d := Fin d) a b hne).fst.subtype_val
  exact (((continuous_const.mul (Complex.continuous_re.comp
    (continuous_const.matrix_mul h).matrix_trace)).sub
    (continuous_const.mul (Complex.continuous_re.comp
      (continuous_const.matrix_mul continuous_snd.subtype_val).matrix_trace))).pow 2)

abbrev lines (d : ℕ) [NeZero d] :=
  (orbitLaw (firstLine d)).prod (orbitLaw (firstLine d))

lemma lines_positive (hd : 2 ≤ d) : ∀ᵐ p ∂lines d, 0 < overlap p.1 p.2 := by
  refine (Measure.ae_prod_iff_ae_ae (measurableSet_lt measurable_const
    continuous_overlap.measurable)).mpr ?_
  filter_upwards [orbitLaw_supported (firstLine d)] with P hP
  filter_upwards [line_overlap_positive hd hP] with Q hQ
  exact (overlap_comm Q P) ▸ hQ

variable [NeZero (d-1)] {Ω : Type*} [MeasurableSpace Ω] {D : Cut Ω}
    {F : Ω → Fin (d-1) → ℝ × ℝ → ℂ} {Q : Matrix (Fin d) (Fin d) ℂ}

theorem Isometry.two_lines (h : Isometry D F Q) (hu : ∀ y i z, ‖F y i z‖ = 1)
    (a b : RowLabel) (ha : a.r ≤ 1) (hb : b.r ≤ 1) (hne : a.v ≠ b.v) :
    let f := fun y => ‖F y 0 (a.r,a.v)-F y 0 (b.r,b.v)‖^2
    Integrable f D.ν ∧ (∫ y, f y ∂D.ν) = ∫ p, lineError Q a b p ∂lines d := by
  intro f
  let l : Fin 2 → RowLabel := ![a,b]
  let k : Fin 2 → Fin (d-1) := fun _ => 0
  have hn : (([0] : List (Fin 2)) ++ [1]).Nodup := by simp
  have hr : Function.Injective (fun i => (l i).v) := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [l,hne,Ne.symm hne]
  have hw (i : Fin 2) : (l i).r ≤ 1 := by fin_cases i <;> simp [l,ha,hb]
  have he : distance F k l [0] [1] = f := by
    funext y
    rw [distance_side hu k l hn]
    simp [side,f,l,k]
  have hh := h 2 k l [0] [1] hn hr hw
  rw [he] at hh
  refine ⟨hh.1,hh.2.trans ?_⟩
  have hs : Scatter.Separated l ([0] ++ [1]) := by simp [Scatter.Separated,l,hne]
  have hstep : orderPlanes (height ∘ k) [0] [1] d hs = step l 0 1 hne :=
    Reorders.unique hs (orderPlanes_spec _ _ _ hs) (Reorders.swap hs hne)
  rw [planeCost_eq _ _ _ _ hs,hstep,classicalCost,mul_div_cancel₀ _ (by norm_num)]
  have hv : planeLaws d (height ∘ k) = fun _ => orbitLaw (firstLine d) := by
    funext i
    rw [planeLaws,firstLine_block]
    rfl
  rw [hv,← (measurePreserving_finTwoArrow (orbitLaw (firstLine d))).integral_comp'
    (lineError Q a b)]
  apply integral_congr_ae
  refine .of_forall fun p => ?_
  simp only [charge,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,coord]
  rfl

end Kpz.Headline.Static
