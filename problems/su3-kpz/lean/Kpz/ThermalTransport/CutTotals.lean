import Kpz.ThermalTransport.CutPackets

/-!
# Finite-wave estimate for an integrated current

The total error is additive in the costs of the factors, with a
single contribution from changing representatives of the current.
-/

noncomputable section

open Filter Kpz.Setting Kpz.Yangian Kpz.ThermalCurrent Kpz.Rows
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator

namespace Kpz.ThermalTransport.GibbsLimit

variable {d : ℕ} [NeZero d] {η : Bond d} {β : ℝ}
    (G : GibbsLimit η β)

variable {G} {q : One d} {C T k : ℝ} {W : ℕ}

theorem packet_primitive {x y z : G.form.H}
    (h : Singlet.IsGen G.form.U y (z-x)) (t : ℝ) :
    HasDerivAt (fun r => G.form.U r
      ((-Complex.I) • G.equilibrium.packet k W y))
      (G.form.U t (G.equilibrium.packet k W z - G.equilibrium.packet k W x)) t := by
  have he := map_flow_derivative (G.equilibrium.packet k W)
    (V:=G.form.U) (G.equilibrium.packet_time k W)
    (primitive_derivative G.form.group h) t
  rwa [map_smul,map_sub] at he

theorem PhysicalCut.integrated (R : ℕ → G.PhysicalCut q) (hp : 0 < G.susceptibility q)
    (hb : ∀ s : ℕ, 1 ≤ s → ‖G.equilibrium.packet k W (R s).b‖ ≤ C * (s:ℝ)^2)
    {L : List (ℕ × ℕ)} (hL : Valid L) (hT : 0 ≤ T)
    {y z : G.form.H} (hy : Singlet.IsGen G.form.U y (z-G.form.embed (spinCurrent η q))) :
    ‖G.equilibrium.packet k W (timeSum G.form.U T (G.form.embed (spinCurrent η q)))‖ ≤
      T * ‖G.equilibrium.packet k W (prodOp (operator R) L z)‖ +
      2 * (Real.sqrt (G.susceptibility q) * C * cost L) +
      2 * ‖G.equilibrium.packet k W y‖ := by
  obtain ⟨S,he,hs⟩ := cut_cost R hp hb hL
  have h := timeSum.cut G.form.group S hT (packet_primitive (k:=k) (W:=W) hy)
  rw [he,norm_smul,norm_neg,Complex.norm_I,one_mul] at h
  rw [G.packet_timeSum,packet_prodOp]
  exact h.trans (by gcongr)

/-- An estimate on the unnormalized wave of the averaged current. -/
theorem PhysicalCut.wave_integrated (R : ℕ → G.PhysicalCut q) (hp : 0 < G.susceptibility q)
    (hb : ∀ s : ℕ, 1 ≤ s → ‖G.equilibrium.packet k W (R s).b‖ ≤ C * (s:ℝ)^2)
    {L : List (ℕ × ℕ)} (hL : Valid L) (hT : 0 ≤ T)
    {y z : G.form.H} (hy : Singlet.IsGen G.form.U y (z-G.form.embed (spinCurrent η q)))
    {A D : ℝ} (hA : ‖G.equilibrium.packet k W y‖ ≤ A) (hW : 1 ≤ W)
    (h : ‖G.equilibrium.wave (prodOp (operator R) L z) k W‖ ≤ D * Real.sqrt W) :
    ‖G.equilibrium.packet k W (timeSum G.form.U T (G.form.embed (spinCurrent η q)))‖ ≤
      T * D + 2 * (Real.sqrt (G.susceptibility q) * C * cost L) + 2 * A := by
  rw [G.wave_norm_eq _ hW,mul_comm D] at h
  have hx := le_of_mul_le_mul_left h (Real.sqrt_pos.mpr
    (show (0:ℝ) < W by exact_mod_cast hW))
  exact (integrated R hp hb hL hT hy).trans (by gcongr)

end Kpz.ThermalTransport.GibbsLimit
