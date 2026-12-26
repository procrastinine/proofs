import Kpz.Ballistic.Leading
import Kpz.ThermalCurrent.VertexQuadraticRigid
import Kpz.ThermalCurrent.VertexQuadraticEnds
import Kpz.Yangian.QuadraticTrain

/-!
# Passing a quadratic register through the chain

The scattering identity uses a derivative with its scalar part removed.
Restoring the derivative of the normalizing factor leaves the same
identity, since scalar multiples of the gate cancel.
-/

noncomputable section

open Matrix Finset Filter Kpz.Lax Kpz.LaxFamily Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.ThermalState
open Kpz.ThermalState.Block Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.ThermalCurrent
open scoped Matrix.Norms.L2Operator Topology InnerProductSpace ComplexConjugate Kronecker

namespace Kpz.Ballistic

open Kpz.Yangian Kpz.ThermalDefect Kpz.ThermalCurrent.Quadratic

namespace LadderGate
variable {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] {N d s : ℕ}
    [NeZero d] {𝔤 : LieAlg N} {V : Rep 𝔤 (Fin d)}
    {h σ : ℝ} {k : Two d} {η : Bond d} {y : Fin N → ℝ}
    (P : Quadratic V α s h)

def family (σ u : ℝ) := P.gate (σ/2*u)

omit [Nonempty α] [NeZero d] in
lemma smooth (σ u : ℝ) : ContDiffAt ℝ 2 (gateFn (family P σ)) u := by
  have hr : ContDiff ℝ 2 (r s h) := by
    unfold r
    apply ContDiff.sqrt (by fun_prop)
    intro t
    rw [← r_sq]
    exact pow_ne_zero _ (r_pos s P.pos t).ne'
  have hn : ContDiff ℝ 2 (fun t => (r s h t:ℂ)⁻¹) :=
    (Complex.ofRealCLM.contDiff.comp hr).inv fun t => by
      change (r s h t:ℂ) ≠ 0
      exact_mod_cast (r_pos s P.pos t).ne'
  have hcoe : ContDiff ℝ 2 (fun x : ℝ => (x:ℂ)) := Complex.ofRealCLM.contDiff
  have hl : ContDiff ℝ 2 P.L := by unfold L; fun_prop
  exact ((hn.smul hl).comp (contDiff_const.mul contDiff_id)).contDiffAt

omit [Nonempty α] [NeZero d] in
lemma derivative (σ u : ℝ) :
    ∃ z : ℂ, deriv (gateFn (family P σ)) u =
      ((σ/2:ℝ):ℂ) • (r s h (σ/2*u):ℂ)⁻¹ • P.tangent (σ/2*u) -
        z • (family P σ u).R := by
  let t := σ/2*u
  let e := deriv (fun t => (r s h t:ℂ)⁻¹) t
  have ht : HasDerivAt (fun x => σ/2*x) (σ/2) u := by
    simpa using (hasDerivAt_id' u).const_mul (σ/2)
  have hd : HasDerivAt (fun v => (P.gate v).R)
      ((r s h t:ℂ)⁻¹ • P.tangent t + e • P.L t) t := by
    rw [hasDerivAt_iff_tendsto_slope]
    exact hasDerivAt_iff_tendsto_slope.mp (P.hasDeriv_gate t)
  refine ⟨-(((σ/2:ℝ):ℂ)*e*(r s h t:ℂ)),?_⟩
  have h' := hd.scomp u ht
  rw [← Complex.coe_smul] at h'
  have hr : (r s h t:ℂ) ≠ 0 := by exact_mod_cast (r_pos s P.pos t).ne'
  change deriv (gateFn (family P σ)) u =
    ((σ/2:ℝ):ℂ) • (r s h t:ℂ)⁻¹ • P.tangent t -
      (-(((σ/2:ℝ):ℂ)*e*(r s h t:ℂ))) • (r s h t:ℂ)⁻¹ • P.L t
  apply h'.deriv.trans
  rw [smul_add,neg_smul,sub_neg_eq_add,smul_smul _ (r s h t:ℂ)⁻¹ (P.L t),
    mul_inv_cancel_right₀ hr,mul_smul]

theorem regular (Q : RationalSquare V) (he : η.h = toCfg k) (hi : Invariant V k)
    (hy : y ≠ 0) (ht : Test V k σ (V.act y)) (u : ℝ) : Regular η (family P σ) u := by
  refine ⟨smooth P σ u,k,he,Eventually.of_forall fun t => ?_⟩
  obtain ⟨z,hz⟩ := derivative P σ t
  rw [hz]
  exact Endpoint.shift (P.physical Q hi hy ht _) z

omit [Nonempty α] in
lemma simple (hv : 0 < V.cT) (σ u : ℝ) : Simple (family P σ u) :=
  fun _ h => P.scalar hv h.symm

omit [Nonempty α] [NeZero d] in
lemma total (σ u : ℝ) (v : Fin N → ℝ) :
    Commute (family P σ u).R
      (localCharge (∑ b, (v b:ℂ) • P.T b) (V.act v)) := by
  rw [localCharge,Rep.act,map_sum,map_sum,← sum_add_distrib]
  refine Commute.sum_right _ _ _ fun i _ => ?_
  rw [map_smul,map_smul,← smul_add]
  exact (P.rotate (σ/2*u) i).smul_right _

end LadderGate

end Kpz.Ballistic
