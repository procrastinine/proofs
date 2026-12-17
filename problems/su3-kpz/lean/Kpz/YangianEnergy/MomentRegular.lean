import Kpz.YangianEnergy.AffineFlows

/-!
# Smoothness of the physical moment in every finite-dimensional family

The crossing estimate is uniform on balls of the parameter space,
since all grouped bonds then have bounded norm. Repeated variations
can therefore be passed through the limit in any finite set of
directions. This proves full regularity of the Gibbs moment.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite Fin.NatCast

namespace Kpz.Yangian

open Kpz.ThermalState Kpz.ThermalHierarchy


open Kpz.Setting Periodic
open scoped Matrix.Norms.L2Operator


open Cells Filter Topology Thermodynamic.AffineFamily

namespace RationalSquare

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {N d m : ℕ} [NeZero d] [NeZero m] {G : LieAlg N} {V : Rep G (Fin d)}
    (Q : RationalSquare V) (v : Fin N → ℝ)
    {F : E →ₗ[ℝ] Flows} {x : Flows} (hx : width x ≤ m)
    (hF : ∀ z, width (F z) ≤ m)

include hx hF in
lemma moment_local :
    LocalGeometric (fun n z => Q.ringMoment v (x+F z) (m*n)) := by
  intro R hR
  have h (z : E) : width (x+F z) ≤ m := by simpa using width_line hx (hF z) 1
  let H (z : E) := (Q.localTerm (h z)).bond
  let K := ‖Q.groupLinear m x‖ + ‖Q.perturbation m F‖ * R
  refine crossing_geometric (cellSpin (V.act v) m) H
    (K := K) (by unfold K; positivity) (fun z _ => (Q.localTerm (h z)).bond_herm) ?_ ?_ ?_
  · intro z hz
    unfold H
    rw [Q.grouped_bond, map_add]
    refine (norm_add_le ..).trans (add_le_add le_rfl ?_)
    exact ((Q.perturbation m F).le_opNorm z).trans
      (mul_le_mul_of_nonneg_left hz (norm_nonneg _))
  · intro z _ n _ hl a b
    unfold H
    rw [← Q.flow_grouped (h z) hl, ← segmentSpin_grouped]
    unfold cellMap
    rw [coe_reindexAlgEquiv, gibbs_change]
    exact Q.segment_mean v ((h z).trans (Nat.le_mul_of_pos_right m (NeZero.pos _))) _ _
  · intro z _ n _ hl
    rw [Q.ringMoment_explicit v _ (Nat.mul_assoc ..),
      Nat.mul_assoc m n 12, Nat.mul_assoc m n 16, Nat.mul_assoc m n 20,
      ← gibbs_change (pack d m (n*32)), Q.flow_grouped (h z) hl]
    exact congrArg (fun Z => (gibbs (hamiltonian hl (H z)) 1 Z).re)
      (crossing_grouped _ _ _ _)

lemma moment_polynomial : (Q.parameterFamily hx hF).MeanPolynomial
    (fun n _ z => Q.ringMoment v (x+F z) (m*(n+1))) := by
  let A (n : ℕ) (_ : E) := crossing (L := m*((n+1)*32)) (V.act v)
    (m*((n+1)*12)) (m*((n+1)*16)) (m*((n+1)*20))
  have ha : BoundedInsertion A := by
    refine ⟨(‖V.act v‖ * m * 64)^2,by positivity,2,?_⟩
    filter_upwards [eventually_ge_atTop 1] with n hn z _
    have ht : (((n+1)*32:ℕ):ℝ) ≤ 64*n := by exact_mod_cast (by omega : (n+1)*32 ≤ 64*n)
    refine (crossing_norm ..).trans ?_
    rw [Nat.cast_mul]
    calc
      _ ≤ (‖V.act v‖ * (m * (64*(n:ℝ))))^2 := by gcongr
      _ = _ := by ring
  have he : (fun n (_ : E) z => Q.ringMoment v (x+F z) (m*(n+1))) =
      (fun n z => (Q.parameterFamily hx hF).mean n (A n z)) := by
    funext n z y
    rw [Q.ringMoment_explicit v _ (Nat.mul_assoc ..), map_add,
      Nat.mul_assoc m (n+1) 12, Nat.mul_assoc m (n+1) 16, Nat.mul_assoc m (n+1) 20]
    rfl
  rw [he]
  exact MeanPolynomial.basic ha

omit [NeZero m] in
theorem moment_regular : ThermalHierarchy.Regular (Q.moment v) := by
  intro E _ _ _ F x
  obtain ⟨m,hm,hx,hF⟩ := finite_width F x
  let _ : NeZero m := ⟨by omega⟩
  refine smooth (Q.moment_polynomial v hx hF) ?_ ?_
  · intro R hR
    obtain ⟨C,q,hc,hp,hr,he⟩ := Q.moment_local v hx hF R hR
    refine ⟨C*q,q,by positivity,hp,hr,?_⟩
    filter_upwards [(tendsto_add_atTop_nat 1).eventually he] with n hn z hz
    rw [mul_right_comm, mul_assoc, ← pow_succ]
    exact hn z hz
  intro z
  have h : width (x+F z) ≤ m := by simpa using width_line hx (hF z) 1
  exact (Q.moment_limit v h).comp (tendsto_add_atTop_nat 1)

omit [NeZero m] in
def momentTrace : TraceData (Q.moment v) :=
  ThermalHierarchy.Regular.trace (Q.moment_regular v) (Q.moment_analytic v) (Q.moment_boost v)

end RationalSquare
end Kpz.Yangian
