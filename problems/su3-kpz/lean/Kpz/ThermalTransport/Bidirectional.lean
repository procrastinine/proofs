import Kpz.ThermalTransport.Unitary

/-!
# Two directions of packet localization

A matrix of operator norm M on a radius-r interval can be swept in
either direction with a buffer of b+1 sites. The bounds below use the
first moments of the remaining register errors and grow only as the
square root of the original support. They hold for every packet length.
-/

noncomputable section
open Matrix Filter Kpz.Lax Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.ThermalState
open scoped Matrix.Norms.L2Operator Topology InnerProduct

namespace Kpz.ThermalTransport.GibbsLimit.Row
open Auxiliary

variable {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]
    {d r : ℕ} [NeZero d] {η : Bond d} {β M : ℝ} {R : Gate α d}
    {G : GibbsLimit η β} (A : G.Row R) (T : Train η R) {v : Loc d}

theorem forward_packet (hs : Summable (weightedStep η β R)) (hv : Test r M v)
    (b : ℕ) (p : ℝ) (W : ℕ) :
    ‖G.equilibrium.packet p W (A.op (G.form.embed v) - G.form.embed (finiteSweep R v (b+1+r)))‖ ≤
      G.packetFactor (r+2) * M * registerTail η β R b := by
  have ht : Tendsto (fun k => G.form.embed (projection R r (physicalSeed R r v) k)) atTop
      (𝓝 (A.op (G.form.embed v))) := by
    simp_rw [projection_physical R hv.support]
    exact (A.finite_limit v).comp (tendsto_add_atTop_nat r)
  have he := G.projection_packet hs ht b p W
  rw [projection_physical R hv.support] at he
  exact he.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    ((physicalSeed_norm R r v).trans hv.bound) (Real.sqrt_nonneg _))
    (registerTail_nonneg _ _ _ _))

theorem reverse_increment (hi : ∀ x, ‖A.op x‖ = ‖x‖) (hv : Test r M v)
    (k : ℕ) (p : ℝ) (W : ℕ) :
    ‖G.equilibrium.packet p W
      (G.form.embed (finiteReverse R v (k+1+1+r)) - G.form.embed (finiteReverse R v (k+1+r)))‖ ≤
      G.packetFactor (r+2) * (T.price β*M) *
        (reverseWeight η β R (k+1) + reverseWeight η β R k) := by
  let u (k : ℕ) := finiteReverse R v (k+1+r)
  have hu (k : ℕ) : Test (k+1+r) M (u k) := finiteReverse_test R (hv.grow (by omega))
  have hd (k : ℕ) :
      ‖(A.op†) (G.form.embed v) - G.form.embed (u k)‖ ≤
        T.price β * M * reverseStep η β R k :=
    (A.reverse_adjoint_error T hi hv.support k).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hv.bound (T.price_nonneg _))
        (reverseStep_nonneg _ _ _ _))
  have hδ : ‖G.form.embed (u (k+1)-u k)‖ ≤ T.price β * M *
      (reverseStep η β R (k+1) + reverseStep η β R k) := by
    rw [map_sub,mul_add]
    exact (norm_sub_le_norm_sub_add_norm_sub _ ((A.op†) (G.form.embed v)) _).trans
      (add_le_add ((norm_sub_rev _ _).trans_le (hd _)) (hd _))
  rw [← map_sub (G.form.embed)]
  refine (G.packet_of_supported ((hu (k+1)).support.sub
    ((hu k).support.grow (by omega))) p W).trans ((mul_le_mul (G.packetFactor_step k r) hδ
      (norm_nonneg _) (mul_nonneg (by positivity) (Real.sqrt_nonneg _))).trans ?_)
  have h₀ := hv.nonneg
  have h₁ := T.price_nonneg β
  have h₂ := zero_lt_one.trans_le (G.packetFactor_ge (r+2))
  calc
    _ = G.packetFactor (r+2) * (T.price β*M) *
        (((k:ℝ)+1) * reverseStep η β R (k+1) + reverseWeight η β R k) := by
      unfold reverseWeight
      ring
    _ ≤ _ := by
      unfold reverseWeight
      have hp := reverseStep_nonneg η β R (k+1)
      push_cast
      gcongr
      linarith

theorem reverse_packet (hi : ∀ x, ‖A.op x‖ = ‖x‖) (hs : Summable (reverseWeight η β R))
    (hv : Test r M v) (b : ℕ) (p : ℝ) (W : ℕ) :
    ‖G.equilibrium.packet p W ((A.op†) (G.form.embed v) -
      G.form.embed (finiteReverse R v (b+1+r)))‖ ≤
        G.packetFactor (r+2) * (T.price β*M) * (reverseTail η β R (b+1) + reverseTail η β R b) := by
  let K := G.packetFactor (r+2) * (T.price β*M)
  have hd := G.packet_tail (A.reverse_limit T hi hs hv.support)
    ((((summable_nat_add_iff 1).mpr hs).add hs).mul_left K) b p W
      (fun j => A.reverse_increment T hi hv j p W)
  refine hd.trans_eq ?_
  rw [tsum_mul_left]
  have ht := ((summable_nat_add_iff (b+1)).mpr hs).tsum_add ((summable_nat_add_iff b).mpr hs)
  unfold reverseTail
  rw [← ht]
  simp only [K,add_assoc]

end Kpz.ThermalTransport.GibbsLimit.Row
