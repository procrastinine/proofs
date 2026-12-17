import Kpz.ThermalPressure.EndCovariance
import Kpz.ThermalPressure.Jet

/-!
# Transporting a one-site spin through a physical cell
-/

noncomputable section

open Matrix Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.ThermalDefect
open Kpz.ThermalState Kpz.Rows.Finite Filter Metric
open scoped Matrix.Norms.Operator ContDiff Kronecker MatrixOrder ComplexOrder Topology

namespace Kpz.ThermalPressure

open Kpz.Yangian.Thermodynamic
variable {d n : ℕ} [NeZero d] {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]


open Kpz.Yangian.Cells Kpz.Yangian.Periodic Kpz.Yangian.Cells.Displacement
open Kpz.ThermalHierarchy Kpz.Yangian.BoundaryRow Kpz.Experiment Finset
variable {N m L : ℕ} [NeZero m] [NeZero L] {G : LieAlg N} {V : LaxFamily.Rep G (Fin d)}
    (Q : RationalSquare V) (v : Fin N → ℝ) {c : Flows} {t : ℝ}
open Fin.NatCast
variable (hc : width c + 1 ≤ m)

def transported (Q : RationalSquare V) (L : ℕ) [NeZero L] (m : ℕ) (q : One d) (z : ℝ) :=
  Ad (walk Q (0:Fin L) m z) (auxHom _ _ q)

omit [NeZero d] in
lemma smooth_transported (m : ℕ) (q : One d) : Smooth (transported Q L m q) :=
  let h := walk_smooth Q (0:Fin L) m
  (h.mul contDiff_const).mul (smooth_star h)

omit [NeZero d] in
lemma moved_plain (q : One d) (m : ℕ) (z : ℝ) :
    eB2 Unit (transported Q L m q z) =
      Probe.moved Q (0:Fin L) m (fun _ => siteHom Unit _ q) z := by
  rw [transported,Ad,map_mul,map_mul,eB2_aux,eB2_conjTranspose]
  rfl

omit [NeZero d] in
lemma carried_input (q : One d) :
    ThermalDefect.inputs m (fun _ => siteHom Unit _ q) = atEntrance m (siteHom Unit _ q) := by
  funext j
  rw [ThermalDefect.inputs,atEntrance]
  by_cases h : j = 0
  · rw [h,Fin.val_zero,iteratedDeriv_zero,Pi.single_eq_same]
  have he : j.val ≠ 0 := fun e => h (Fin.ext e)
  rw [Pi.single_eq_of_ne h]
  exact (jet_const (siteHom Unit _ q) j.val).trans (ite_eq_right he)

omit [NeZero d] in
lemma encode_injective (m d : ℕ) : Function.Injective (encodeRegister Unit d m) := by
  intro A B e
  ext ⟨a,x⟩ ⟨b,y⟩
  have h := congrFun (congrFun e (a,finFunctionFinEquiv x)) (b,finFunctionFinEquiv y)
  simpa only [encode_entry,Equiv.symm_apply_apply] using h

lemma endpoint_constant (h : width c ≤ m) (q : One d) :
    coefficients c (Probe.endpoint Q m (fun _ => siteHom Unit _ q)) =
      siteHom Unit _ ((encode d m).symm (firstMap Q m c ((-Complex.I) • q))) := by
  have he := registerMap_first Q h (1:Mat Unit) q
  rw [← siteHom_apply,← siteHom_apply,← carried_input,registerMap_inputs Q contDiff_const h] at he
  have hh := congrArg ((-Complex.I) • ·) he
  have hx : ThermalDefect.response Q m (fun _ => siteHom Unit _ q) c =
      Complex.I • encodeRegister Unit d m
        (coefficients c (Probe.endpoint Q m (fun _ => siteHom Unit _ q))) := by
    simp only [ThermalDefect.response,coefficients,BoundaryRow.jet,ThermalDefect.coefficient,
      ← Complex.coe_smul,smul_comm _ Complex.I,← Finset.smul_sum,map_smul]
  rw [hx,smul_smul,neg_mul,Complex.I_mul_I,neg_neg,one_smul] at hh
  apply encode_injective
  rw [hh,encodeRegister,Cells.extend_site,AlgEquiv.toAlgHom_apply,AlgEquiv.apply_symm_apply,
    map_smul,map_smul]

lemma moved_coefficient (h : width c ≤ m) (q : One d) :
    coefficients c (transported Q m m q) =
      siteHom (Fin d) _ ((encode d m).symm (firstMap Q m c ((-Complex.I) • q))) := by
  let X := fun _ : ℝ => siteHom Unit (Fin d) q
  have he : eB2 Unit (coefficients c (transported Q m m q)) =
      eA2 (Fin d) (coefficients c (Probe.endpoint Q m X)) := by
    let F := (eB2 Unit (β:=Fin d) (d:=d) (r:=m)).toLinearMap.restrictScalars ℝ
    rw [show eB2 Unit (coefficients c (transported Q m m q)) =
        coefficients c (fun z => F (transported Q m m q z)) from
          (coefficients_map c (smooth_transported Q _ _) F).symm]
    rw [show (fun z => F (transported Q m m q z)) = Probe.moved Q (0:Fin m) m X from
      funext (moved_plain Q q m)]
    rw [coefficients,coefficients,map_sum]
    refine sum_congr rfl fun n hn => ?_
    rw [← Complex.coe_smul,← Complex.coe_smul,map_smul]
    exact congrArg ((c n:ℂ) • ·) (moved_eq Q (show Smooth X from contDiff_const)
      (n:=n) (by have := width_le.mp h n hn; omega))
  unfold X at he
  rw [endpoint_constant Q h,eA2_site,← eB2_site (α:=Unit) (β:=Fin d)] at he
  ext ⟨a,x⟩ ⟨b,y⟩
  have hz := congrFun (congrFun he (((),a),x)) (((),b),y)
  simpa only [eB2_apply,ite_true,mul_one] using hz

end Kpz.ThermalPressure
