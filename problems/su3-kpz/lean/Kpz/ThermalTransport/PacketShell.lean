import Kpz.ThermalTransport.PacketRadius

/-!
# Resolving exponentially small errors in a thermal momentum wave

The constants below allow approximation to begin at a positive radius.
For a time-dependent observable this radius can be the distance
travelled at the propagation speed.
-/

noncomputable section

open Filter Kpz.Setting Kpz.Yangian Kpz.ThermalCurrent Kpz.Rows
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator

namespace Kpz.ThermalTransport.GibbsLimit

variable {d : ℕ} [NeZero d] {η : Bond d} {β : ℝ}
    (G : GibbsLimit η β)

variable {C ρ : ℝ} {W a n : ℕ}

/-- An approximant at each radius n ≥ W. The radius multiplier a and
the decay rate do not depend on the starting point. -/
def ApproximableFrom (W a : ℕ) (C ρ : ℝ) (x : G.form.H) : Prop :=
  ∀ n : ℕ, W ≤ n → ∃ v : Loc d, Supported v (a*n) ∧ ‖G.form.embed v - x‖ ≤ C*ρ^n

theorem ApproximableFrom.sequence {G : GibbsLimit η β} {x : G.form.H}
    (h : G.ApproximableFrom W a C ρ x) :
    ∃ v : ℕ → Loc d, ∀ n : ℕ, W ≤ n →
      Supported (v n) (a*n) ∧ ‖G.form.embed (v n) - x‖ ≤ C*ρ^n := by
  choose v hv using fun n => h (max W n) (le_max_left _ _)
  exact ⟨v,fun n hn => by simpa only [max_eq_right hn] using hv n⟩

lemma packet_diff_step (hC : 0 ≤ C) (hρ : 0 ≤ ρ) (h₁ : ρ < 1)
    (hn : 1 ≤ n) {u v : Loc d} {x : G.form.H}
    (hu : Supported u (a*n)) (hv : Supported v (a*(n+1)))
    (eu : ‖G.form.embed u - x‖ ≤ C*ρ^n) (ev : ‖G.form.embed v - x‖ ≤ C*ρ^(n+1))
    (k : ℝ) (L : ℕ) :
    (n:ℝ) * dist (G.equilibrium.packet k L (G.form.embed u))
      (G.equilibrium.packet k L (G.form.embed v)) ≤
      (4*G.packetFactor a*C) * ((n:ℝ)^2 * ρ^n) := by
  have he : ‖G.form.embed (u-v)‖ ≤ 2*C*ρ^n := by
    rw [map_sub,← dist_eq_norm]
    refine (dist_triangle _ x _).trans ?_
    rw [dist_comm x,dist_eq_norm,dist_eq_norm]
    have hp := pow_le_pow_of_le_one hρ h₁.le (Nat.le_succ n)
    exact (add_le_add eu (ev.trans (mul_le_mul_of_nonneg_left hp hC))).trans_eq (by ring)
  have hd := G.packet_of_supported ((hu.grow (Nat.mul_le_mul_left a (Nat.le_succ n))).sub hv) k L
  rw [dist_eq_norm,← map_sub,← map_sub]
  have hF := G.packetFactor_nonneg a
  refine (mul_le_mul_of_nonneg_left
    (hd.trans (mul_le_mul (G.packetFactor_scaled_succ hn a) he (norm_nonneg _) (by positivity)))
    (Nat.cast_nonneg n)).trans_eq ?_
  ring

def shellCost (a : ℕ) (C ρ : ℝ) :=
  4 * G.packetFactor a * C * ∑' n : ℕ, (n:ℝ)^2 * ρ^n

theorem shellCost_nonneg (a : ℕ) (hC : 0 ≤ C) (hρ : 0 ≤ ρ) :
    0 ≤ G.shellCost a C ρ :=
  mul_nonneg (by have := G.packetFactor_nonneg a; positivity)
    (tsum_nonneg fun _ => by positivity)

theorem packet_diff_total (hC : 0 ≤ C) (hρ : 0 ≤ ρ) (h₁ : ρ < 1)
    (hW : 1 ≤ W) {x : G.form.H} {v : ℕ → Loc d}
    (h : ∀ n : ℕ, W ≤ n →
      Supported (v n) (a*n) ∧ ‖G.form.embed (v n) - x‖ ≤ C*ρ^n)
    (k : ℝ) (L n : ℕ) (hn : W ≤ n) :
    (W:ℝ) * dist (G.equilibrium.packet k L (G.form.embed (v W)))
      (G.equilibrium.packet k L (G.form.embed (v n))) ≤ G.shellCost a C ρ := by
  have hf := dist_le_Ico_sum_dist (fun j => G.equilibrium.packet k L (G.form.embed (v j))) hn
  refine (mul_le_mul_of_nonneg_left hf (Nat.cast_nonneg W)).trans ?_
  have hp := G.packetFactor_nonneg a
  have hs := summable_pow_mul_geometric_of_norm_lt_one 2
    (show ‖ρ‖ < 1 by rwa [Real.norm_eq_abs,abs_of_nonneg hρ])
  unfold shellCost
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (hs.sum_le_tsum (Finset.Ico W n) (fun _ _ => by positivity)) (by positivity))
  rw [Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj => ?_
  have hw := (Finset.mem_Ico.mp hj).1
  have hu := h j hw
  have hv := h (j+1) (Nat.le_succ_of_le hw)
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hw) dist_nonneg).trans
    (G.packet_diff_step hC hρ h₁ (hW.trans hw) hu.1 hv.1 hu.2 hv.2 k L)

theorem packet_diff_limit (hC : 0 ≤ C) (hρ : 0 ≤ ρ) (h₁ : ρ < 1)
    (hW : 1 ≤ W) {x : G.form.H} {v : ℕ → Loc d}
    (h : ∀ n : ℕ, W ≤ n →
      Supported (v n) (a*n) ∧ ‖G.form.embed (v n) - x‖ ≤ C*ρ^n)
    (k : ℝ) (L : ℕ) :
    dist (G.equilibrium.packet k L (G.form.embed (v W)))
      (G.equilibrium.packet k L x) ≤ G.shellCost a C ρ / W := by
  have ht : Tendsto (fun n => G.form.embed (v n)) atTop (𝓝 x) := by
    rw [tendsto_iff_dist_tendsto_zero]
    have he := (tendsto_pow_atTop_nhds_zero_of_lt_one hρ h₁).const_mul C
    rw [mul_zero] at he
    refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ he
    filter_upwards [eventually_ge_atTop W] with n hn
    rw [dist_eq_norm]
    exact (h n hn).2
  rw [le_div_iff₀ (show (0:ℝ) < W by exact_mod_cast hW),mul_comm]
  refine le_of_tendsto (((tendsto_const_nhds.dist
    ((G.equilibrium.packet k L).continuous.continuousAt.tendsto.comp ht))).const_mul _) ?_
  exact (eventually_ge_atTop W).mono fun n hn => G.packet_diff_total hC hρ h₁ hW h k L n hn

end Kpz.ThermalTransport.GibbsLimit
