import Kpz.ThermalPressure.Temperature
import Kpz.ThermalPressure.SpeedMoment
import Kpz.LaxChain.RowCoefficient

/-!
# Recovering the quadratic coefficient from a chosen spin

The direction in the Lie algebra can be arbitrary. Its squared length
fixes the normalization of the trace on the auxiliary spin. In particular
no averaging over directions is necessary.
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



variable (Q : RationalSquare V) (v : Fin N → ℝ) {x : Coeff m} {c : Flows}
    (hv : V.act v ≠ 0) (hb : b * N = ((∑ i, (v i)^2 : ℝ) : ℂ))


def endColour (m : ℕ) [NeZero m] (c : Flows) :=
  firstMap Q m c ((-Complex.I) • V.act v)

include hv hb in
theorem full_energy_colour (hc : Periodic.width c + 1 ≤ m) :
    fullEnergy Q b hc = bare (Q.cellEnergy hc) (Q.cellEnergy hc) 0 (endColour Q v m c) 0 := by
  have hw := (RationalSquare.length_positive v hv).ne'
  unfold fullEnergy endColour
  simp only [channel_energy Q v hc hv,Finset.sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,← mul_assoc,hb]
  rw [spin_response,Kpz.LaxChain.ntr_act_mul_act]
  have hn : ((∑ i, (v i)^2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hw
  rw [Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_mul,Complex.ofReal_mul,
    Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_div,Complex.ofReal_one]
  field_simp
  norm_num
  ring

def atColour (L : Line Q m) (v : Fin N → ℝ) : ℝ → ℂ :=
  energy (Q.cellEnergy L.base) (Q.cellEnergy L.direction) 1
    (fun _ : Unit => endColour Q v m L.b) 0

omit [NeZero d] in
lemma endColour_scale (x : Coeff m) (β : ℝ) :
    endColour Q v m (β • x).val = (β:ℂ) • endColour Q v m x.val := by
  change endColour Q v m (β • x.val) = _
  rw [← zero_add (β • x.val)]
  simp only [endColour,firstMap,bareMap,registerMap,LinearMap.comp_apply,LinearMap.coe_mk,
    AddHom.coe_mk,response_affine,map_add,map_smul]
  simp [ThermalDefect.response]
  exact smul_comm _ _ _

lemma atColour_eval (x : Coeff m) (β : ℝ) :
    atColour Q (affine Q 0 x) v β =
    bare (Q.cellEnergy (fits (β • x))) (Q.cellEnergy (fits (β • x))) 0
      (endColour Q v m x.val) 0 := by
  have he : (affine Q 0 x).interaction β = (β • x).val := zero_add _
  have h (c : Flows) (he : (affine Q 0 x).interaction β = c) (hc : Periodic.width c + 1 ≤ m) :
      atColour Q (affine Q 0 x) v β =
      bare (Q.cellEnergy hc) (Q.cellEnergy hc) 0 (endColour Q v m x.val) 0 := by
    subst c
    let L := affine Q 0 x
    erw [bond_affine Q L.base L.direction β hc]
    simp only [atColour,energy,density,offset,Pi.zero_apply,smul_zero,add_zero,
      Fintype.sum_unique,one_mul]
    exact bare_base _ _ _ _
  exact h _ he _


lemma full_energy_ray (Q : RationalSquare V) (b : ℂ) (x : Coeff m) (β : ℝ) :
    fullEnergy Q b (fits (β • x)) = (β:ℂ)^2 * directionEnergy (affine Q 0 x) b β := by
  calc
    _ = fullEnergy Q b (fits (0 + β • x)) :=
      congrArg (fun y : Coeff m => fullEnergy Q b (fits y)) (zero_add (β • x)).symm
    _ = endEnergy (affine Q 0 x) b β :=
      full_energy_line (affine Q 0 x) b β (fits (0 + β • x))
    _ = _ := endEnergy_scale (show (affine Q 0 x).a = 0 from rfl) _ _

include hv hb in
theorem direction_colour (x : Coeff m) (β : ℝ) :
    directionEnergy (affine Q 0 x) b β = atColour Q (affine Q 0 x) v β := by
  have h (t : ℝ) (ht : t ≠ 0) :
      directionEnergy (affine Q 0 x) b t = atColour Q (affine Q 0 x) v t := by
    apply mul_left_cancel₀ (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr ht))
    rw [← full_energy_ray,full_energy_colour Q v hv hb,endColour_scale,
      atColour_eval,bare_scale]
  by_cases hβ : β = 0
  · subst β
    have f : ContinuousAt (directionEnergy (affine Q 0 x) b) 0 :=
      (energy_analytic _ _ _ _ _ _).continuousAt
    have g : ContinuousAt (atColour Q (affine Q 0 x) v) 0 :=
      (energy_analytic _ _ _ _ _ _).continuousAt
    exact tendsto_nhds_unique_of_eventuallyEq
      (tendsto_nhdsWithin_of_tendsto_nhds (s:={(0:ℝ)}ᶜ) f.tendsto)
      (tendsto_nhdsWithin_of_tendsto_nhds g.tendsto)
      (eventually_mem_nhdsWithin.mono h)
  exact h _ hβ

end Kpz.ThermalPressure
