import Kpz.ThermalTransport.LagBound
import Kpz.ThermalTransport.Window
import Kpz.ThermalTransport.PacketNorm
import Kpz.ThermalTransport.ProjectionWave

/-!
# Bounding a momentum fibre using one finite wave

If the support radius is at most a fixed multiple of W, the wave of
length W is itself local on that scale. Static clustering bounds its
longer waves, and shifting through the fixed wave costs only an error
tending to zero. No bound on the norm of the original local vector
appears on the right.
-/

noncomputable section

open Filter Kpz.Setting Kpz.Yangian Kpz.ThermalCurrent Kpz.Rows
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator

namespace Kpz.ThermalTransport.GibbsLimit

variable {d : ℕ} [NeZero d] {η : Bond d} {β : ℝ}
    (G : GibbsLimit η β)

theorem packetFactor_nonneg (a : ℕ) : 0 ≤ G.packetFactor a :=
  Real.sqrt_nonneg _

theorem packetFactor_mul {W : ℕ} (hW : 1 ≤ W) (a : ℕ) :
    G.packetFactor (a*W) ≤ G.packetFactor a * Real.sqrt W := by
  have hw : (1:ℝ) ≤ W := by exact_mod_cast hW
  have ht := G.tailMass_nonneg
  unfold packetFactor
  rw [← Real.sqrt_mul (by positivity)]
  apply Real.sqrt_le_sqrt
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left hw ht]

theorem packetFactor_scaled_succ {n : ℕ} (hn : 1 ≤ n) (a : ℕ) :
    G.packetFactor (a*(n+1)) ≤ G.packetFactor a * (2*n) := by
  refine (G.packetFactor_mul (by omega) a).trans
    (mul_le_mul_of_nonneg_left ?_ (G.packetFactor_nonneg a))
  have hh : (1:ℝ) ≤ n := by exact_mod_cast hn
  rw [Real.sqrt_le_iff]
  push_cast
  exact ⟨by positivity,by nlinarith⟩

lemma wave_norm_eq (x : G.form.H) {W : ℕ} (hW : 1 ≤ W) (k : ℝ) :
    ‖G.equilibrium.wave x k W‖ =
      Real.sqrt W * ‖G.equilibrium.packet k W x‖ := by
  have hw : (0:ℝ) < W := by exact_mod_cast hW
  rw [Equilibrium.packet_apply,norm_smul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (by positivity),mul_inv_cancel_left₀ (by positivity)]

theorem packet_local_transfer {W a : ℕ} (hW : 1 ≤ W)
    {v : Loc d} (hv : Supported v (a*W)) (k : ℝ) :
    ∀ᶠ L in atTop, ‖G.equilibrium.packet k L (G.form.embed v)‖ ≤
      G.packetFactor (a+1) * ‖G.equilibrium.packet k W (G.form.embed v)‖ + (W:ℝ)⁻¹ := by
  have hw : (0:ℝ) < W := by exact_mod_cast hW
  have hp := testWave_supported hv k W
  rw [← Nat.succ_mul] at hp
  have ht := (G.equilibrium.packet_wave (G.form.embed v) k W).norm
  rw [norm_zero] at ht
  filter_upwards [ht.eventually_lt_const (show (0:ℝ) < 1 by exact one_pos)] with L hL
  let x := G.form.embed v
  let A := G.equilibrium.packet k L (G.equilibrium.wave x k W)
  let B := (W:ℂ) • G.equilibrium.packet k L x
  change ‖A-B‖ < 1 at hL
  have hB : ‖B‖ ≤ ‖A‖ + 1 := by
    simpa only [sub_sub_cancel] using (norm_sub_le A (A-B)).trans
      (add_le_add le_rfl hL.le)
  have hc := (G.packet_of_supported hp k L).trans
    (mul_le_mul_of_nonneg_right (G.packetFactor_mul hW (a+1)) (norm_nonneg _))
  rw [G.testWave_embed,G.wave_norm_eq _ hW] at hc
  have hi : ‖A‖ ≤ (W:ℝ) * (G.packetFactor (a+1) *
      ‖G.equilibrium.packet k W x‖) := hc.trans_eq (by
    rw [mul_assoc,← mul_assoc (Real.sqrt (W:ℝ)),Real.mul_self_sqrt (by positivity),mul_left_comm])
  unfold B at hB
  rw [norm_smul,Complex.norm_natCast] at hB
  apply le_of_mul_le_mul_left _ hw
  rw [mul_add,mul_inv_cancel₀ hw.ne']
  exact hB.trans (add_le_add hi le_rfl)

end Kpz.ThermalTransport.GibbsLimit
