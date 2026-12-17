import Kpz.ThermalFlow.MagnonPhysical

/-!
# The dispersion and equilibrium tests for the transport laws

At zero inverse temperature, the exact curvature computed on finite rings
determines whether the current overlap vanishes. Away from zero inverse
temperature the same criterion can be expressed entirely as a static
correlation across a cut.
-/

noncomputable section

open Matrix Finset Filter Topology Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open Kpz.ThermalState Kpz.ThermalHierarchy Kpz.ThermalCurrent Kpz.ThermalTransport
open scoped Kronecker

namespace Kpz.Yangian

open Kpz.Setting Block Periodic RootConstruction Magnon

variable {N d m : ℕ} [NeZero d] {G : LieAlg N} {V : Rep G (Fin d)} {c : Flows}
    {p J : One d} {κ : ℝ} {v : Fin N → ℝ}


namespace RationalSquare

variable (Q : RationalSquare V)

include Q in
theorem exists_simple (hv : V.act v ≠ 0) :
    ∃ p J κ, SimpleMode V p J κ := by
  have hd := Kpz.Experiment.two_le_of_traceless hv (V.trace_act v)
  have hy : v ≠ 0 := fun h => hv (by rw [h,V.act_zero])
  let S := (Q.test v).setting hd Q.herm Q.invariant hy two_ne_zero
  let _ : NeZero N := ⟨S.N_pos.ne'⟩
  exact simple_mode (V:=V) S.cV_pos

theorem trace_magnon_curvature (S : SimpleMode V p J κ) (hv : V.act v ≠ 0) (c : Flows) :
    overlap (Q.moment v) G.Cadj c 0 =
      -Q.susceptibility v 0 * deriv (deriv (dispersion κ c)) 0 / κ := by
  rw [(Q.statics v hv).trace_overlap,curvature,eq_div_iff S.positive.ne']
  ring

theorem thermalZeros_curvature (S : SimpleMode V p J κ) (hv : V.act v ≠ 0) :
    0 ∈ Q.thermalZeros c ↔ deriv (deriv (dispersion κ c)) 0 = 0 := by
  rw [Q.thermalZeros_trace v hv,curvature,mul_eq_zero_iff_left
    (mul_ne_zero (by norm_num : (-2:ℝ) ≠ 0) S.positive.ne')]

theorem thermalZeros_moment (hv : V.act v ≠ 0) {β : ℝ} (hb : β ≠ 0) :
    β ∈ Q.thermalZeros c ↔ Q.moment v (β • c) = 0 := by
  have H := Q.statics v hv
  rw [Q.mem_thermalZeros v β hv,H.potential.overlap_eq _ _ hb,div_eq_zero_iff,
    or_iff_left hb,mul_eq_zero_iff_left (neg_ne_zero.mpr H.casimir.ne')]

end RationalSquare

namespace Range

variable {A : Obs d (m+1)} {F : ∀ L, Obs d L}

/-- For a nontrivial invariant interaction conserving one ordered pair
in the bulk, a single possible exceptional temperature is common to
all spin directions. The spin correlations and the one-magnon energies
both refer to the original local density. -/
theorem Represents.superdiffusion (ha : Represents V A F) (hh : Aᴴ = A)
    (hv : V.act v ≠ 0) (hp : PairTest V F v) (hn : ¬ Ends (interval (traceFree A))) :
    ∃ (t : ℝ) (ht : 0 < t) (Q : RationalSquare (Rescale.representation V ht.ne')) (c : Flows),
      c ≠ 0 ∧ width c ≤ m+1 ∧
      Ends (fun L => interval (traceFree A) L - combination (Density Q) L c) ∧
      (Q.thermalZeros c).Subsingleton ∧
      (∃ p J κ, SimpleMode (Rescale.representation V ht.ne') p J κ) ∧
      (∀ p J κ, SimpleMode (Rescale.representation V ht.ne') p J κ →
        IsDispersion A p J (dispersion κ c) ∧
        (0 ∈ Q.thermalZeros c ↔ deriv (deriv (dispersion κ c)) 0 = 0)) ∧
      ∀ w : Fin N → ℝ, V.act w ≠ 0 →
        (∀ β : ℝ, β ≠ 0 → (β ∈ Q.thermalZeros c ↔ Q.moment (t⁻¹ • w) (β • c) = 0)) ∧
        ∀ {n : ℕ} [NeZero n] (hc : width c + 1 ≤ n) (β : ℝ),
          ∃ (X : Spectrum) (Y : Correlation),
            SiteTransport A (V.act w) Q hc (t⁻¹ • w) β X Y ∧
            (β ∉ Q.thermalZeros c → Laws X Y) := by
  obtain ⟨t,ht,Q,c,h0,hw,he,hs,_,H⟩ := ha.full_transport hh hv hp hn
  have ho (w : Fin N → ℝ) (h : V.act w ≠ 0) :
      (Rescale.representation V ht.ne').act (t⁻¹ • w) ≠ 0 := by
    rw [Rescale.observable]
    exact h
  refine ⟨t,ht,Q,c,h0,hw,he,hs,Q.exists_simple (ho v hv),?_,?_⟩
  · intro p J κ S
    exact ⟨S.measured Q he hw,Q.thermalZeros_curvature S (ho v hv)⟩
  · intro w hw'
    exact ⟨fun _ hb => Q.thermalZeros_moment (ho w hw') hb,H w hw'⟩

end Range

end Kpz.Yangian
