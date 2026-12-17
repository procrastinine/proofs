import Kpz.YangianEnergy.MeanLimit
import Kpz.YangianEnergy.ResponseAnalytic

/-!
# Putting a finite family of flows into common cells

The support width of a finite-dimensional family is bounded by the
largest width among its basis vectors. Within that width the grouped
bond is linear in all coefficients. This controls the norm of an
arbitrary perturbation by the volume times the parameter norm.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite Fin.NatCast

namespace Kpz.Yangian

open Kpz.ThermalState Kpz.ThermalHierarchy


open Kpz.Setting Periodic
open scoped Matrix.Norms.L2Operator


open Cells Filter Topology

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem Periodic.finite_width (F : E →ₗ[ℝ] Flows) (x : Flows) :
    ∃ m : ℕ, 1 ≤ m ∧ width x ≤ m ∧ ∀ z, width (F z) ≤ m := by
  let b := Module.finBasis ℝ E
  let m := univ.sup fun i => width (F (b i))
  refine ⟨m + width x + 1, by omega, by omega, ?_⟩
  intro z
  apply width_le.mpr
  intro n hn
  by_contra h
  have hv (i) : F (b i) n = 0 := by
    apply Finsupp.notMem_support_iff.mp
    intro hi
    have hk : width (F (b i)) ≤ m := le_sup (f := fun j => width (F (b j))) (mem_univ i)
    exact h (((width_le.mp hk) n hi).trans (by omega))
  have he := congrArg F (b.sum_repr z)
  rw [map_sum] at he
  simp only [map_smul] at he
  have ht := congrArg (fun c : Flows => c n) he
  simp [hv] at ht
  exact (Finsupp.mem_support_iff.mp hn) ht.symm

namespace RationalSquare

variable {N d m : ℕ} [NeZero d] [NeZero m] {G : LieAlg N} {V : Rep G (Fin d)}
    (Q : RationalSquare V)

def groupLinear (m : ℕ) [NeZero m] : Flows →ₗ[ℝ] Two (d^m) :=
  ((twoMap d m).toLinearMap.restrictScalars ℝ).comp
    (∑ a : Fin m, Q.flowDensity (index m 2 (0,a)))

theorem grouped_bond {x : Flows} (hx : width x ≤ m) :
    (Q.localTerm hx).bond = Q.groupLinear m x := by
  rw [groupLinear,LinearMap.comp_apply,LinearMap.sum_apply]
  rfl

variable {F : E →ₗ[ℝ] Flows} {x : Flows} (hx : width x ≤ m)
    (hF : ∀ z, width (F z) ≤ m)

def perturbation (m : ℕ) [NeZero m] (F : E →ₗ[ℝ] Flows) : E →L[ℝ] Two (d^m) :=
  ((Q.groupLinear m).comp F).toContinuousLinearMap

include hF in
lemma field_cost {L : ℕ} [NeZero L] (hL : 4 ≤ L) (v : E) :
    ‖Q.flow (m*L) (F v)‖ ≤ L * (‖Q.perturbation m F‖ * ‖v‖) := by
  refine (Q.flow_norm (hF v) hL).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [Q.grouped_bond]
  exact (Q.perturbation m F).le_opNorm v

def parameterFamily (hx : width x ≤ m) (hF : ∀ z, width (F z) ≤ m) :
    Thermodynamic.AffineFamily E (fun n => Cfg d (m*((n+1)*32))) where
  base n := Q.flow (m*((n+1)*32)) x
  field n := (Q.flow (m*((n+1)*32))).comp F
  herm n z := by
    rw [LinearMap.comp_apply,← map_add]
    exact Q.flow_herm _
  star n z := Q.flow_herm _
  commute n z v := by
    have hs := Nat.le_mul_of_pos_right m (NeZero.pos ((n+1)*32))
    rw [LinearMap.comp_apply,LinearMap.comp_apply,← map_add]
    exact Q.flow_commute ((by simpa using width_line hx (hF z) 1 : width (x + F z) ≤ m).trans hs)
      ((hF v).trans hs)
  cost := by
    refine ⟨64 * ‖Q.perturbation m F‖, by positivity, ?_⟩
    filter_upwards [eventually_ge_atTop 1] with n hn v
    refine (Q.field_cost hF (show 4 ≤ (n+1)*32 by omega) v).trans ?_
    have ht : (((n+1)*32:ℕ):ℝ) ≤ 64 * n := by exact_mod_cast (by omega : (n+1)*32 ≤ 64*n)
    exact (mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ ‖Q.perturbation m F‖ * ‖v‖)).trans_eq
      (by ring)

end RationalSquare
end Kpz.Yangian
