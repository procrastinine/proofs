import Kpz.ThermalTransport.TimeSignal

/-!
# Controlling one spectral window from one finite wave length

The radius of approximation need only fit in the chosen wave length.
In particular a time integral whose support grows linearly with time
can be used at the same time scale as its spectral window.
-/

noncomputable section

open Filter Kpz.Setting Kpz.Yangian Kpz.ThermalCurrent Kpz.Rows
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator

namespace Kpz.ThermalTransport.GibbsLimit

variable {d : ℕ} [NeZero d] {η : Bond d} {β : ℝ}
    (G : GibbsLimit η β)

open Set

theorem transferCost_le {T C ρ : ℝ} {W : ℕ} (a : ℕ) (hT : 1 ≤ T)
    (hW : T ≤ W) (hC : 0 ≤ C) (hρ : 0 ≤ ρ) :
    G.transferCost a (T*C) ρ / W ≤ G.transferCost a C ρ := by
  have hw : (0:ℝ) < W := zero_lt_one.trans_le (hT.trans hW)
  rw [div_le_iff₀ hw,mul_comm _ (W:ℝ)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hW (G.transferCost_pos a hC hρ).le)
  have he : G.shellCost a (T*C) ρ = T * G.shellCost a C ρ := by
    unfold shellCost
    ring
  unfold transferCost
  rw [he]
  linarith

theorem timeSum_window {v : Loc d} {r W a : ℕ} (hv : Supported v r)
    {T k w C ρ D : ℝ} (hT : 1 ≤ T) (hW : T ≤ W)
    (hw : 0 ≤ w) (ht : T*w ≤ 1/2)
    (hC : 0 ≤ C) (hρ : 0 ≤ ρ) (h₁ : ρ < 1)
    (hl : G.ApproximableFrom W a (T*C) ρ (timeSum G.form.U T (G.form.embed v)))
    (hb : ‖G.equilibrium.packet k W (timeSum G.form.U T (G.form.embed v))‖ ≤ D) :
    T * ‖(G.momentum k).P (Icc (-w) w) ((G.momentum k).embed v)‖ ≤
      2 * (G.packetFactor (a+1) * D + G.transferCost a C ρ) := by
  have h₀ : 0 ≤ T := zero_le_one.trans hT
  have hn : 1 ≤ W := by exact_mod_cast hT.trans hW
  apply G.timeSum_project hv h₀ hw ht
  filter_upwards [hl.transfer hn (mul_nonneg h₀ hC) hρ h₁ k] with L hL
  exact hL.trans (add_le_add (mul_le_mul_of_nonneg_left hb (G.packetFactor_nonneg _))
    (G.transferCost_le a hT hW hC hρ))

/-- A two-cell current always has support radius one. -/
theorem spinCurrent_supported (η : Bond d) (q : One d) :
    Supported (spinCurrent η q) 1 :=
  HL_mono (Iv_subset (by omega) (by norm_num)) (emb_mem 0 (η.jcur2 q))

def probeCost (q : One d) (a : ℕ) (D C ρ : ℝ) :=
  (G.susceptibility q)⁻¹ * (2 * (G.packetFactor (a+1) * D + G.transferCost a C ρ))^2

theorem probeCost_pos {q : One d} (hp : 0 < G.susceptibility q) (a : ℕ)
    {D C ρ : ℝ} (hD : 0 ≤ D) (hC : 0 ≤ C) (hρ : 0 ≤ ρ) :
    0 < G.probeCost q a D C ρ := by
  have := G.packetFactor_nonneg (a+1)
  have := G.transferCost_pos a hC hρ
  unfold probeCost
  positivity

theorem probe_current {q : One d} (hc : η.Conserves q) (hp : 0 < G.susceptibility q)
    {W a : ℕ} {T k w C ρ D A : ℝ} (hA : 1 ≤ A) (hT : 1 ≤ T) (hW : T ≤ W)
    (hw : 0 ≤ w) (ht : T*w ≤ 1/2)
    (hC : 0 ≤ C) (hρ : 0 ≤ ρ) (h₁ : ρ < 1)
    (hl : G.ApproximableFrom W a (T*C) ρ
      (timeSum G.form.U T (G.form.embed (spinCurrent η q))))
    (hb : ‖G.equilibrium.packet k W (timeSum G.form.U T (G.form.embed (spinCurrent η q)))‖ ≤
      D * A) :
    (G.charge q hc hp).spectrum.currentMass k w ≤ G.probeCost q a D C ρ * (A/T)^2 := by
  have he := G.timeSum_window (spinCurrent_supported η q) hT hW hw ht hC hρ h₁ hl hb
  have h₀ := zero_lt_one.trans_le hT
  rw [G.currentMass_eq q hc hp,probeCost,mul_assoc,← mul_pow]
  refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ?_ _) (by positivity)
  rw [← mul_div_assoc,le_div_iff₀ h₀,mul_comm]
  exact he.trans (by nlinarith [mul_le_mul_of_nonneg_left hA (G.transferCost_pos a hC hρ).le])

end Kpz.ThermalTransport.GibbsLimit
