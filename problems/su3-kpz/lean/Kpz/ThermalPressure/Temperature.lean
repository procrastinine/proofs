import Kpz.ThermalPressure.Potential

/-!
# Temperature dependence of the signed time factor

The divided difference extends across zero, where the coefficient is
the first interaction coordinate times the positive trace ratio.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.ThermalDefect
open Kpz.ThermalState Kpz.Rows.Finite Filter Metric
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder Topology
open Kpz.Yangian.Thermodynamic
open Kpz.Yangian.Cells Kpz.Yangian.Periodic Kpz.Yangian.Cells.Displacement
open Kpz.Profile Kpz.Profile.Cut Kpz.ThermalState.Fusion
open Kpz.ThermalHierarchy Kpz.Profile.Cut.Jet

variable {d N k m : ℕ} [NeZero d] [NeZero m] {G : LieAlg N} {V : Rep G (Fin d)}
    {Q : RationalSquare V} {site i : RowIndex k}
    {α : Type} [Fintype α] [DecidableEq α] {A : Rep G α}
    {J I L : Type} [Fintype J] [Fintype I] [Fintype L]
    {D : ℕ} {b : ℂ}


open Set
namespace Kpz.ThermalPressure
open Kpz.ThermalDefect.Slots




lemma ratio_pos (site : RowIndex k) : 0 < (ratio k (site.1.val+1) (site.2+1)).re := by
  let u := Fusion.width site
  have e : ratio k (site.1.val+1) (site.2+1) =
      ((amplitude site.1 * (u*(u+k)) / ((k:ℝ)^2 - 1) : ℝ) : ℂ) := by
    rw [Fusion.ratio,area_eq]
    unfold u Fusion.width
    push_cast
    rfl
  have hu := Fusion.width_pos site
  have ha := lt_of_lt_of_le zero_lt_one (amplitude_one site.1)
  have hk : (1:ℝ) < k := by exact_mod_cast (show 1 < k by have := site.1.isLt;omega)
  have hd : 0 < (k:ℝ)^2 - 1 := by nlinarith
  rw [e,Complex.ofReal_re]
  exact div_pos (mul_pos ha (mul_pos hu (by positivity))) hd

def timeFactor (site : RowIndex k) (Q : RationalSquare V) (b : ℂ) (x : Coeff m) :=
  ThermalHierarchy.overlap (potential site Q b) 1 x

variable (site Q b) (x : Coeff m)

lemma timeFactor_zero :
    timeFactor site Q b x 0 = (Fusion.ratio k (site.1.val+1) (site.2+1)).re * x.val 0 := by
  let L := affine Q 0 x
  let R := fun t : ℝ =>
    (Fusion.ratio k (site.1.val+1) (site.2+1)).re * x.val 0 - 2/(k:ℝ)*t*directionValue L b t
  have ha : AnalyticAt ℝ R 0 := analyticAt_const.fun_sub
    ((analyticAt_const.fun_mul analyticAt_id).fun_mul (direction_analytic L b 0))
  have h : L.a = 0 := rfl
  have e : (fun t : ℝ => potential site Q b (t • x)) = -(fun t : ℝ => t * R t) := by
    rw [potential_ray]
    exact funext fun t => congrArg Neg.neg (speed_scale h site b t)
  have hd := ((hasDerivAt_id' (0:ℝ)).fun_mul ha.differentiableAt.hasDerivAt).neg.deriv
  rw [timeFactor,ThermalHierarchy.overlap_zero,e,hd]
  simp [R]

lemma timeFactor_nonzero {β : ℝ} (hβ : β ≠ 0) :
    timeFactor site Q b x β = fullSpeed site Q b (fits (β • x)) / β := by
  rw [timeFactor,ThermalHierarchy.overlap,dslope_of_ne _ hβ,slope_def_field,zero_smul,potential_zero,
    sub_zero,sub_zero,potential]
  ring

lemma timeFactor_formula (β : ℝ) :
    timeFactor site Q b x β =
      (Fusion.ratio k (site.1.val+1) (site.2+1)).re * x.val 0 - 2/(k:ℝ) * β * directionValue (affine Q 0 x) b β := by
  by_cases hβ : β = 0
  · simp [hβ,timeFactor_zero]
  have h : (affine Q 0 x).a = 0 := rfl
  have e := congrFun (potential_ray site Q b x) β
  rw [potential,Pi.neg_apply,neg_inj,speed_scale h site b β] at e
  rw [timeFactor_nonzero Q site b x hβ,e,mul_div_cancel_left₀ _ hβ]
  rfl


lemma timeFactor_deriv_zero :
    deriv (timeFactor site Q b x) 0 = -(2/(k:ℝ)) * directionValue (affine Q 0 x) b 0 := by
  have hd := direction_analytic (affine Q 0 x) b 0
  have he := ((((hasDerivAt_id' (0:ℝ)).const_mul (2/(k:ℝ))).fun_mul
    hd.differentiableAt.hasDerivAt).const_sub
    ((Fusion.ratio k (site.1.val+1) (site.2+1)).re * x.val 0)).deriv
  rw [funext (timeFactor_formula Q site b x)]
  simpa using he

variable {site Q b x}

theorem timeFactor_cancellation (h : CutPotential (potential (m:=m) site Q b))
    (hx : x ≠ 0) {β : ℝ} (he : timeFactor site Q b x β = 0) :
    deriv (timeFactor site Q b x) β < 0 ∧
    (∀ t, timeFactor site Q b x t = 0 ↔ t = β) ∧
    (0 < β ↔ 0 < x.val 0) ∧ (β < 0 ↔ x.val 0 < 0) := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := h.cancellation zero_lt_one hx he
  have hρ := ratio_pos site
  change 0 < β ↔ 0 < timeFactor site Q b x 0 at h₃
  change β < 0 ↔ timeFactor site Q b x 0 < 0 at h₄
  rw [timeFactor_zero,mul_pos_iff_of_pos_left hρ] at h₃
  rw [timeFactor_zero,← neg_pos (a:=_ * _),← mul_neg,mul_pos_iff_of_pos_left hρ,neg_pos] at h₄
  exact ⟨h₁,h₂,h₃,h₄⟩

variable {F : PhysicalFamily Q site} {A : ∀ i, Rep G (F.rows i).Aux}

/-- The temperature test for one fixed interaction, over the whole real axis. -/
theorem rectangular_temperature (h : ∀ i, Chart (F.rows i) (A i) i D)
    (g : ∀ i, SwapChart (A i))
    (ht : ∀ i j l, ntr ((A i).T j * (A i).T l) = if j=l then (variance i:ℂ)*b else 0)
    (hx : x ≠ 0) :
    AnalyticOnNhd ℝ (timeFactor site Q b x) univ ∧
    (∀ β, deriv (timeFactor site Q b x) β < 0) ∧
    (x.val 0 = 0 → ∀ β, timeFactor site Q b x β = 0 ↔ β = 0) ∧
    (∀ β, timeFactor site Q b x β = 0 →
      (∀ t, timeFactor site Q b x t = 0 ↔ t = β) ∧
      (0 < β ↔ 0 < x.val 0) ∧ (β < 0 ↔ x.val 0 < 0)) := by
  have hc := rectangular_potential h g ht m
  refine ⟨hc.overlap_analytic 1 x,hc.overlap_deriv_neg zero_lt_one hx,?_,fun _ he =>
    (timeFactor_cancellation hc hx he).2⟩
  intro he
  exact (timeFactor_cancellation hc hx (β:=0) (by rw [timeFactor_zero,he,mul_zero])).2.1

end Kpz.ThermalPressure
