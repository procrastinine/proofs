import Kpz.ThermalPressure.Time

/-!
# Removing the apparent singularity at infinite temperature

On a line through the origin the inserted end spin is proportional to
the inverse temperature. Keeping the background field fixed, its second
coefficient is exactly quadratic in that spin.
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


namespace Kpz.ThermalPressure

lemma bare_zero (η θ : Bond d) (X Y : One d) :
    bare η θ 0 X Y = bare η θ 0 X 0 := by
  unfold bare quad
  refine congrArg (secondCoeff (E:=ℂ)) ?_
  funext w
  unfold test
  rw [← Complex.ofReal_zero,gauge_real,gauge_real,Complex.ofReal_zero,
    zero_smul,zero_smul]

lemma bare_scale (η θ : Bond d) (X Y : One d) (c : ℂ) :
    bare η θ 0 (c • X) Y = c ^ 2 * bare η θ 0 X 0 := by
  obtain ⟨_,_,h⟩ := common_disk η θ
  rw [bare_zero]
  unfold bare
  have he := h.quad_scale (mem_ball_self h.radius) (siteHom Unit _ X) (siteHom Unit _ 0) c
  simpa only [map_smul,map_zero,smul_zero] using he

lemma energy_scale {ι : Type} [Fintype ι] (η θ : Bond d) (b : ℂ) (B : ι → One d) (t : ℝ) :
    energy η θ b 0 B t = (t:ℂ)^2 * energy η θ b B 0 t := by
  unfold energy density offset
  simp only [Pi.zero_apply,zero_add,smul_zero,add_zero,bare_scale]
  rw [← Finset.mul_sum,mul_left_comm]

omit [NeZero d] in
lemma endSpin_zero (Q : RationalSquare V) (m : ℕ) [NeZero m] :
    endSpin Q m 0 = 0 := by
  funext i
  simp [endSpin,firstMap,bareMap,registerMap,ThermalDefect.response]

/-- The quadratic coefficient with the direction of the interaction held fixed. -/
def directionEnergy (L : Line Q m) (b : ℂ) :=
  energy (Q.cellEnergy L.base) (Q.cellEnergy L.direction) b (endSpin Q m L.b) 0

def directionValue (L : Line Q m) (b : ℂ) (t : ℝ) := (directionEnergy L b t).re

variable {L : Line Q m}

lemma direction_analytic (L : Line Q m) (b : ℂ) (t : ℝ) :
    AnalyticAt ℝ (directionValue L b) t :=
  (Complex.reCLM.analyticAt _).comp (energy_analytic _ _ _ _ _ _)

lemma endEnergy_scale (h : L.a = 0) (b : ℂ) (t : ℝ) :
    endEnergy L b t = (t:ℂ)^2 * directionEnergy L b t := by
  unfold endEnergy
  rw [congrArg (endSpin Q m) h,endSpin_zero,energy_scale]
  rfl

lemma end_scale (h : L.a = 0) (b : ℂ) (t : ℝ) :
    endValue L b t = t^2 * directionValue L b t := by
  rw [endValue,endEnergy_scale h,← Complex.ofReal_pow,Complex.re_ofReal_mul]
  rfl


lemma speed_scale (h : L.a = 0) (site : RowIndex k) (b : ℂ) (t : ℝ) :
    speed site L b t = t * ((ratio k (site.1.val+1) (site.2+1)).re * L.b 0 -
        2 / (k:ℝ) * t * directionValue L b t) := by
  simp only [speed,Line.interaction,h,zero_add,Finsupp.smul_apply,smul_eq_mul,end_scale h]
  ring

lemma end_derivative (h : L.a = 0) (b : ℂ) (t : ℝ) :
    deriv (endValue L b) t = 2 * t * directionValue L b t + t^2 * deriv (directionValue L b) t := by
  have he := (((hasDerivAt_id' t).pow 2).fun_mul
    (direction_analytic L b t).differentiableAt.hasDerivAt).deriv
  rw [funext (end_scale h b)]
  simpa using he

lemma end_curvature (h : L.a = 0) (b : ℂ) :
    deriv (deriv (endValue L b)) 0 = 2 * directionValue L b 0 := by
  rw [funext (end_derivative h b)]
  have hd := direction_analytic L b 0
  have he := ((((hasDerivAt_id' (0:ℝ)).const_mul 2).fun_mul hd.differentiableAt.hasDerivAt).fun_add
    (((hasDerivAt_id' (0:ℝ)).pow 2).fun_mul hd.deriv.differentiableAt.hasDerivAt)).deriv
  simpa using he

end Kpz.ThermalPressure
