import Kpz.ThermalCorrected.FieldBond
import Kpz.ThermalState.Coercivity

/-!
# Positivity at zero inverse temperature in a fixed field

With only a commuting field in the Gibbs exponent, every site
has its own spin symmetry. Correlations between distinct sites
therefore vanish. The end response reduces to the variance on
one site, which has a positive lower bound uniform in the length.
-/

noncomputable section
namespace Kpz.ThermalTransport.FiniteRow

open Kpz.Yangian Kpz.Yangian.Corrected
open Kpz.Lax Kpz.LaxFamily Kpz.ThermalCurrent Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalTransport.Auxiliary Kpz.ThermalState
open Matrix Finset Filter Topology
open scoped Kronecker Matrix.Norms.L2Operator
attribute [local instance 100] LieRing.ofAssociativeRing

variable {d n m r : ℕ} [NeZero d] {S : Cartesian (One d)} {η : Bond d}

variable {p : One d} {H : Obs d n} {i j : Fin n}

omit [NeZero d] in
theorem spin_cross_zero (v : Cartesian.Vector S S) (h : Commute H (loc i (S 0))) (hne : i ≠ j) :
    gibbs H 1 (loc i (S 2)*loc j (S 2)) = 0 := by
  have hc := loc_comm hne (S 0) (S 2)
  have ha : adM (S 0) (S 1) = Complex.I • S 2 := v.xy
  have he : loc i (S 0)*(loc i (S 1)*loc j (S 2)) - (loc i (S 1)*loc j (S 2))*loc i (S 0) =
      Complex.I • (loc i (S 2)*loc j (S 2)) := by
    rw [Matrix.mul_assoc _ (loc j (S 2)),← hc,← Matrix.mul_assoc,← Matrix.mul_assoc,← Matrix.sub_mul,
      ← ad_apply,ad_loc,ha,loc_smul,Matrix.smul_mul]
  have hg := congrArg (gibbs H 1) he
  rw [gibbs_sub,gibbs_cycle _ _ _ _ h,sub_self,gibbs_smul] at hg
  exact (mul_eq_zero.mp hg.symm).resolve_left Complex.I_ne_zero

theorem fieldBond_site (hp : pᴴ = p) {q : One d} (hc : Commute p q) (i : Fin (n+1)) :
    Commute ((fieldBond hp).HZ 0 (n+1)) (loc i q) := by
  rw [fieldBond_HZ]
  refine Commute.sum_left _ _ _ fun j _ => ?_
  by_cases hj : j.castSucc = i
  · rw [hj,commute_iff_eq,loc_mul_loc,loc_mul_loc,hc.eq]
  · exact loc_comm hj _ _

theorem field_edge_positive (hp : pᴴ = p) (hs : ∀ i, Commute p (S i))
    (hS : Isotropic η S) (hn : S 2 ≠ 0) :
    0 < edgeResponse (fieldBond hp) 1 (fun n => loc (0:Fin (n+1)) (S 2)) (S 2) := by
  have hη : Isotropic (fieldBond hp) S :=
    ⟨hS.herm,hS.vector,fun i => fieldBond_conserves hp (hs i)⟩
  have ht : FirstSites (fun n => loc (0:Fin (n+1)) (S 2)) 0 := by
    simpa using (FirstSites.scaled (1:ℂ) (S 2))
  refine lt_of_lt_of_le (coercivityConstant_pos (fieldBond hp) 1 _ hn)
    (ge_of_tendsto (edgeResponse_limit (hη.basis_zero 2 1) ht) (Eventually.of_forall fun n => ?_))
  rw [edgeProbe,edgeMatrix_value,Matrix.mul_sum,gibbs_sum,sum_eq_single (0:Fin (n+1))]
  · have hc := coercive (fieldBond hp) 1 (S 2) {(0:Fin (n+1))} (fun _ => 1) (hS.basis_trace 2) hn
    simpa [weightedSpin,amplitudeSq,conjTranspose_loc,hS.herm] using hc
  · exact fun j _ hj => spin_cross_zero hS.vector (fieldBond_site hp (hs 0) _) (Ne.symm hj)
  · simp

end Kpz.ThermalTransport.FiniteRow
