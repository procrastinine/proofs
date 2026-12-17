import Kpz.ThermalRegister.PhysicalCovariance
import Kpz.ThermalVertex.SpinSymmetry
import Kpz.ThermalCells.CellRotations
import Kpz.YangianBoundary.OrderedOverlap
import Kpz.ThermalRegister.CurrentCovariance

/-!
# Removing additive observables without spatial reflection

If a physical spin occurs once in the matrix algebra of a
microscopic site, a covariant pairing with this spin is determined
by its restriction to the spin generators. This applies even
when an interaction cell is a tensor product of several sites.
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Kpz.Rows.Finite
open Kpz.ThermalVertex Kpz.ThermalCurrent.Sparse
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.ThermalRegister.Response

variable {N d n : ℕ} {G : LieAlg N} {α : Type} [Fintype α] [DecidableEq α]
    {V : Rep G (Fin d)} {i : Fin n} {M : Joint α d n} {E : Finset (Fin n)}

open Kpz.ThermalState.Block Filter Topology
open scoped MatrixOrder ComplexOrder

variable [NeZero d] {η : Bond d} {h : Two d} {σ β : ℝ} {v y : Fin N → ℝ}

open Kpz.Yangian.Cells Kpz.ThermalTransport Kpz.ThermalHierarchy
namespace Cell

variable {m : ℕ} [NeZero m]

omit [NeZero d] in
lemma trace_zero (B : One d →ₗ[ℂ] One d →ₗ[ℂ] ℂ)
    (hc : ∀ a X Y, B (adM (V.T a) X) Y + B X (adM (V.T a) Y) = 0)
    (hs : SingleSpin V) (hv : 0 < V.cT)
    (hz : ∀ a, B (V.T a) (V.T a) = 0) (v : Fin N → ℝ) (Y : One d) :
    B (V.act v) Y = 0 := by
  let D : Module.End ℂ (One d) :=
    { toFun X := Matrix.of fun i j => B X (eu j i)
      map_add' := by intro X Z; ext i j; simp
      map_smul' := by intro c X; ext i j; simp }
  have hd (X Z : One d) : B X Z = Matrix.trace (D X * Z) := by
    rw [matrix_eq_sum_eu Z]
    simp only [map_sum,map_smul,Finset.mul_sum,Matrix.mul_smul,Matrix.trace_sum,
      Matrix.trace_smul,smul_eq_mul,trace_unit]
    rfl
  have hcov : Covariant V D := by
    intro a
    apply LinearMap.ext
    intro X
    change D (adM (V.T a) X) = adM (V.T a) (D X)
    ext i j
    have h := hc a X (eu j i)
    rw [hd,trace_unit,hd,ad_apply (V.T a) (eu j i),Matrix.mul_sub,Matrix.trace_sub,
      ← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.trace_mul_comm _ (V.T a),
      ← Matrix.mul_assoc,trace_unit,trace_unit] at h
    rw [ad_apply (V.T a) (D X),Matrix.sub_apply]
    linear_combination h
  obtain ⟨z,hz'⟩ := hs D hcov
  have hT (a : Fin N) : D (V.T a) = z • V.T a := by
    simpa only [V.act_single] using hz' (Pi.single a 1)
  have he (a : Fin N) : B (V.T a) Y = 0 := by
    have h := hz a
    rw [hd,hT,Matrix.smul_mul,Matrix.trace_smul,smul_eq_mul] at h
    have ht : Matrix.trace (V.T a * V.T a) ≠ 0 := by
      intro hh
      have e := V.trace_orth a a
      rw [ntr,hh,mul_zero,ite_eq_left rfl] at e
      exact Complex.ofReal_ne_zero.mpr hv.ne' e.symm
    rw [hd,hT,(mul_eq_zero.mp h).resolve_right ht,zero_smul,Matrix.zero_mul,Matrix.trace_zero]
  simp [Rep.act,he]

variable {ξ : Bond (d^m)}

omit [NeZero d] [NeZero m] in
lemma spin_add (X Y : One d) (m : ℕ) :
    cellSpin (X+Y) m = cellSpin X m + cellSpin Y m := by
  simp only [cellSpin,Periodic.charge,loc_add,Finset.sum_add_distrib]
  rfl

omit [NeZero d] [NeZero m] in
lemma spin_smul (z : ℂ) (X : One d) (m : ℕ) :
    cellSpin (z • X) m = z • cellSpin X m := by
  simp only [cellSpin,Periodic.charge,loc_smul,← Finset.smul_sum]
  rfl

def localTest (ξ : Bond (d^m)) (n : ℕ) : One d →ₗ[ℂ] Obs (d^m) (edges n+1) where
  toFun X := padL (d^m) 0 (edges n+1) (n+1) 2 (ξ.jcur2 (cellSpin X m))
  map_add' X Y := by
    simp only [spin_add,Bond.jcur2,loc_add,Matrix.mul_add,Matrix.add_mul,
      add_sub_add_comm,smul_add,map_add]
  map_smul' z X := by
    simp only [spin_smul,Bond.jcur2,loc_smul,Matrix.mul_smul,Matrix.smul_mul,
      ← smul_sub,map_smul,RingHom.id_apply]
    rw [smul_comm]

def dualTest (ξ : Bond (d^m)) (β : ℝ) (n : ℕ) : One d →ₗ[ℂ] One d →ₗ[ℂ] ℂ where
  toFun X :=
    { toFun Y := gibbs (chainH ξ n) β (localTest ξ n X * sumSpin (cellSpin Y m) (edges n+1))
      map_add' := by
        intro Y Z
        simp only [spin_add,sumSpin,loc_add,Finset.sum_add_distrib,Matrix.mul_add,gibbs_add]
      map_smul' := by
        intro z Y
        simp only [spin_smul,sumSpin,loc_smul,← Finset.smul_sum,Matrix.mul_smul,
          gibbs_smul,RingHom.id_apply,smul_eq_mul] }
  map_add' X Y := by
    apply LinearMap.ext
    intro Z
    simp only [LinearMap.add_apply,LinearMap.coe_mk,AddHom.coe_mk,map_add,Matrix.add_mul,gibbs_add]
    rfl
  map_smul' z X := by
    apply LinearMap.ext
    intro Z
    simp only [LinearMap.smul_apply,LinearMap.coe_mk,AddHom.coe_mk,map_smul,Matrix.smul_mul,
      gibbs_smul,RingHom.id_apply,smul_eq_mul]
    rfl

omit [NeZero m] in
lemma dual_ad (hc : ∀ a, ξ.Conserves (cellSpin (V.T a) m)) (β : ℝ) (n : ℕ)
    (a : Fin N) (X Y : One d) :
    dualTest ξ β n (adM (V.T a) X) Y + dualTest ξ β n X (adM (V.T a) Y) = 0 := by
  let i := edges n+1
  let p := cellSpin (V.T a) m
  have h := gibbs_total_ad 0 β p (hc a) (localTest ξ n X * sumSpin (cellSpin Y m) i)
  have hX : adM (sumSpin p i) (localTest ξ n X) = localTest ξ n (adM (V.T a) X) := by
    change adM (sumSpin p i) (padL _ _ _ _ _ _) = padL _ _ _ _ _ _
    rw [current_ad (hc a) (by unfold i edges; omega),cellSpin_ad]
  have hY : adM (sumSpin p i) (sumSpin (cellSpin Y m) i) =
      sumSpin (cellSpin (adM (V.T a) Y) m) i := by
    unfold sumSpin
    rw [map_sum]
    exact sum_congr rfl fun j _ => by rw [total_ad,show p = cellSpin (V.T a) m by rfl,cellSpin_ad]
  change gibbs _ _ (adM (sumSpin p i) _) = 0 at h
  rw [ad_mul,hX,hY,gibbs_add] at h
  exact h

variable (B : RationalSquare V) {c : Flows} (hc : Periodic.width c + 1 ≤ m)

theorem dual_diag (β : ℝ) (n : ℕ) (a : Fin N) :
    dualTest (B.cellEnergy hc) β n (V.T a) (V.T a) = 0 := by
  let E := B.cellEnergy hc
  let q := cellSpin (V.T a) m
  have hc' := B.cell_basis hc a
  have hz : spinDeriv (chainH E n) (sumSpin q (edges n+1)) = 0 := by
    rw [spinDeriv, (show Commute (chainH E n) (sumSpin q (edges n+1)) from
      E.HZ_comm_total hc' _ _).eq,sub_self,smul_zero]
  have h := gibbs_spinDeriv (chainH E n) (chainH E n)
    (chainQ q n * sumSpin q (edges n+1)) β (Commute.refl _)
  rw [spinDeriv_mul,hz,Matrix.mul_zero,add_zero] at h
  have hj : Kpz.ThermalState.current (chainH E n) (chainQ q n) = chainJ E q n := by
    simpa only [V.act_single] using B.cell_current_eq hc (Pi.single a 1) n
  change gibbs (chainH E n) β
    (padL _ _ _ _ _ (E.jcur2 q) * sumSpin q (edges n+1)) = 0
  rw [current_at_center hc',← hj,Kpz.ThermalState.current,Matrix.neg_mul,gibbs_neg,h,neg_zero]

theorem additive_zero (hs : SingleSpin V) (hv : 0 < V.cT)
    (β : ℝ) (n : ℕ) (v : Fin N → ℝ) (Y : One d) :
    gibbs (chainH (B.cellEnergy hc) n) β
      (chainJ (B.cellEnergy hc) (cellSpin (V.act v) m) n *
        sumSpin (cellSpin Y m) (edges n+1)) = 0 := by
  rw [← current_at_center (B.cell_conservation hc v)]
  exact trace_zero _ (dual_ad (B.cell_basis hc) β n) hs hv (dual_diag B hc β n) v Y

end Cell
end Kpz.ThermalRegister.Response

