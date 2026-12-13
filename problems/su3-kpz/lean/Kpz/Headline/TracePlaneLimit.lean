import Kpz.Headline.TraceLineKernel
import Kpz.Profile.WaveHaarTurn

/-!
# Convergence of the two-row cost for every height
-/

noncomputable section

open Real Matrix MeasureTheory Filter Set
open scoped Topology Matrix.Norms.L2Operator ComplexConjugate

namespace Kpz.Headline.Static

open Kpz.Profile Kpz.Profile.Scatter Kpz.Profile.Scatter.Cell Kpz.Profile.PhaseWord
open Kpz.Profile.UniformColour

variable {d : ℕ} [NeZero d]

theorem plane_error_limit {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    (Q : Matrix (Fin d) (Fin d) ℂ) (P : Plane (Fin d)) {a : ι → RowLabel} {b : RowLabel}
    (hv : Tendsto (fun i => (a i).v) l (𝓝 b.v))
    (hr : Tendsto (fun i => (a i).r) l (𝓝 b.r))
    (hb : b.r ≤ 1) (ha : ∀ᶠ i in l, (a i).v ≠ b.v ∧ (a i).r ≤ 1) :
    Tendsto (fun i => ∫ p, lineError Q (a i) b p ∂(orbitLaw P).prod (orbitLaw P))
      l (𝓝 0) := by
  let c : Plane (Fin d) → ℝ := fun T => (trace (Q*T.val)).re
  have hc : Continuous c :=
    Complex.continuous_re.comp (continuous_const.matrix_mul continuous_subtype_val).matrix_trace
  obtain ⟨B,hB⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  have he (r : RowLabel) (h : r.r ≤ 1) (T : Plane (Fin d)) :
      |r.r*(trace (Q*T.val)).re| ≤ B := by
    rw [abs_mul,abs_of_pos r.positive]
    exact (mul_le_of_le_one_left (abs_nonneg _) h).trans
      (by simpa only [c,Real.norm_eq_abs] using hB T (mem_univ T))
  rw [← integral_zero (μ:=(orbitLaw P).prod (orbitLaw P)) (G:=ℝ)]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => (B+B)^2)
    (ha.mono fun i hi => (lineError_continuous Q (a i) b hi.1).aestronglyMeasurable)
    ?_ (integrable_const _) ?_
  · filter_upwards [ha] with i hi
    refine .of_forall fun p => ?_
    let T := (exchangePair (a i) b hi.1 p).1
    unfold lineError
    rw [Real.norm_of_nonneg (sq_nonneg _),← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans
      (add_le_add (he (a i) hi.2 T) (he b hb p.2))) 2
  filter_upwards [transverse_ae P] with p hp
  have h₁ := exchange_limit hp hv hr
  have h₂ := (Complex.continuous_re.comp
    (continuous_const (y:=Q) |>.matrix_mul continuous_id).matrix_trace).continuousAt.tendsto.comp h₁
  have h₃ := ((hr.mul h₂).sub_const (b.r*(trace (Q*p.2.val)).re)).pow 2
  simpa only [lineError, Function.comp_def,id_eq,sub_self,zero_pow (by decide : 2 ≠ 0)] using h₃


variable {Ω : Type*} [MeasurableSpace Ω] {D : Cut Ω}
    {F : Ω → Fin (d-1) → ℝ × ℝ → ℂ} {Q : Matrix (Fin d) (Fin d) ℂ}

theorem Isometry.two_planes (h : Isometry D F Q) (hu : ∀ y i z, ‖F y i z‖ = 1)
    (i : Fin (d-1)) (a b : RowLabel) (ha : a.r ≤ 1) (hb : b.r ≤ 1) (hne : a.v ≠ b.v) :
    let f := fun y => ‖F y i (a.r,a.v)-F y i (b.r,b.v)‖^2
    Integrable f D.ν ∧ (∫ y, f y ∂D.ν) = ∫ p, lineError Q a b p ∂(orbitLaw (firstBlock d (height i))).prod
      (orbitLaw (firstBlock d (height i))) := by
  intro f
  let l : Fin 2 → RowLabel := ![a,b]
  let k : Fin 2 → Fin (d-1) := fun _ => i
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
  have hv : planeLaws d (height ∘ k) = fun _ => orbitLaw (firstBlock d (height i)) := rfl
  rw [hv,← (measurePreserving_finTwoArrow (orbitLaw (firstBlock d (height i)))).integral_comp'
    (lineError Q a b)]
  apply integral_congr_ae
  refine .of_forall fun p => ?_
  simp only [charge,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,coord]
  rfl

end Kpz.Headline.Static
