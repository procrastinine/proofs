import Kpz.YangianEnergy.ExchangeError
import Kpz.YangianEnergy.MomentVariation
import Kpz.YangianEnergy.StaticInput

/-!
# Susceptibility from the exchange variation

The two thermodynamic limits can be taken along the same sequence of
rings. Since the cuts grow farther apart linearly in their length, the
finite-ring Ward error vanishes along this sequence.
-/

noncomputable section

open Matrix Finset Filter Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open Kpz.Setting Kpz.ThermalState Kpz.ThermalTransport Kpz.ThermalHierarchy
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator

namespace Kpz.Yangian.RationalSquare

open Cells Periodic Fin.NatCast

variable {N d : ℕ} [NeZero d] {G : LieAlg N} {V : Rep G (Fin d)}
    (Q : RationalSquare V) (v : Fin N → ℝ)

theorem moment_exchange (x : Flows) :
    direction (Q.moment v) x (axis 0) = -2/G.Cadj * Q.susceptibility v x := by
  let m := 2*width x + 3
  let _ : NeZero m := ⟨by unfold m; omega⟩
  have hm : 2*width x < m := by unfold m; omega
  have hx : width x ≤ m := by omega
  have hy : width (axis 0) ≤ m := (width_single 0).trans (by unfold m; omega)
  have hp : Probe.width .spin ≤ m := show 1 ≤ m from NeZero.pos m
  obtain ⟨D,hd⟩ := Q.exchange_rate v hm
  have ht : Tendsto (fun r : ℕ => 2*r) atTop atTop :=
    tendsto_atTop_mono (fun r => Nat.le_mul_of_pos_left r (by norm_num : 0 < 2)) tendsto_id
  have hs : Tendsto (fun r : ℕ => 2*r*32) atTop atTop :=
    tendsto_atTop_mono (fun r => by change r ≤ 2*r*32; omega) tendsto_id
  have h₁ := (Q.response_limit v hp hx).comp hs
  have h₂ := (Q.moment_derivative_limit v hx hy).comp ht
  have hD : Tendsto (fun r : ℕ => D.bound r (m*(2*r*32))) atTop (𝓝 0) := by
    convert D.tends_zero (m*2) using 1
    funext r
    rw [show m*(2*r*32) = m*2*(r*32) by ring]
  have hzero : 2 * Q.response v .spin x + G.Cadj * direction (Q.moment v) x (axis 0) = 0 := by
    apply abs_nonpos_iff.mp
    refine le_of_tendsto_of_tendsto ((h₁.const_mul 2).add (h₂.const_mul G.Cadj)).abs hD ?_
    filter_upwards [eventually_ge_atTop 1] with r hr
    let _ : NeZero r := ⟨by omega⟩
    have hl : 4 ≤ 2*r*32 := by omega
    have he := hd (L:=2*r*32) (n:=2*r) (r:=r) hl rfl hr le_rfl
    have hder := (Q.momentCurve_hasDerivAt v hx hy (n:=2*r) 0).deriv
    have hL' := hl.trans (Nat.le_mul_of_pos_left _ (NeZero.pos m))
    simp only [tilt, one_smul, zero_smul, add_zero, Q.flow_axis, Q.chargeAt_zero hL'] at hder
    dsimp only [Function.comp_apply]
    rw [hder, mul_neg, ← sub_eq_add_neg]
    exact he
  unfold susceptibility
  have := G.Cadj_pos
  field_simp
  linarith

def static_edges (hv : V.act v ≠ 0) : (Q.momentTrace v).Edges :=
  Q.momentEdges v hv G.Cadj_pos (Q.moment_exchange v)

def static_boundary (hv : V.act v ≠ 0)
    (B : Boundary (Q.moment v) G.Cadj (Q.susceptibility v 0)) :
    Static (Q.moment v) (Q.susceptibility v) G.Cadj :=
  Q.hierarchyStatic v hv G.Cadj_pos (Q.moment_exchange v) B

end Kpz.Yangian.RationalSquare
