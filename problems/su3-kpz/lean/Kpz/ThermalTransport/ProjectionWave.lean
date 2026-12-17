import Kpz.ThermalTransport.PacketNorm
import Kpz.ThermalTransport.FreshCut

/-!
# Packet estimates from successive finite projections

The difference of two consecutive approximations has a controlled
support and is bounded in the Gibbs norm by the register left at the
previous site. Summing the packet bounds of these differences controls
the error at every momentum and every packet length.
-/

noncomputable section
open Matrix Filter Kpz.Lax Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.ThermalState
open scoped Matrix.Norms.L2Operator Topology

namespace Kpz.ThermalTransport

variable {d r s : ℕ} [NeZero d] {η : Bond d} {β : ℝ}

theorem Supported.grow {v : Loc d} (h : Supported v r) (hrs : r ≤ s) : Supported v s :=
  HL_mono (Iv_subset (by omega) (by push_cast; omega)) h

theorem Supported.sub {v w : Loc d} (hv : Supported v r) (hw : Supported w r) :
    Supported (v-w) r := Submodule.sub_mem _ hv hw

theorem Supported.add {v w : Loc d} (hv : Supported v r) (hw : Supported w r) :
    Supported (v+w) r := Submodule.add_mem _ hv hw

theorem Supported.smul {v : Loc d} (hv : Supported v r) (z : ℂ) :
    Supported (z • v) r := Submodule.smul_mem _ z hv

namespace Auxiliary

variable {α : Type} [Fintype α] [DecidableEq α]
    (R : Gate α d) (A : Joint α d (2*r+1)) (k : ℕ)

theorem projection_support : Supported (projection R r A k) (k+r) := by
  exact HL_mono (Iv_subset (by omega) (by push_cast; omega)) (emb_mem _ _)

variable [Nonempty α]

theorem projection_inBox {n : ℕ} (h : k+r ≤ n+1) :
    inBox n 0 (projection R r A k) = ptrA (stage R A (edges n) (n+1-r) k) := by
  have he := congrArg ptrA (projection_eq R A h)
  rwa [siteBox,Gate.ptrA_siteHomG,Gate.ptrA_siteHomG] at he

def stepCost (η : Bond d) (β : ℝ) :=
  (2 * localityFactor η (β/2) + 1) * correctionBound η (β/2)^4

theorem stepCost_nonneg (η : Bond d) (β : ℝ) : 0 ≤ stepCost η β := by
  have := localityFactor_pos η (β/2)
  unfold stepCost
  positivity

end Auxiliary

namespace GibbsLimit
open Auxiliary

variable {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]
    (G : GibbsLimit η β) (R : Gate α d) (A : Joint α d (2*r+1))

theorem projection_increment (k : ℕ) :
    ‖G.form.embed (projection R r A (k+1) - projection R r A k)‖ ≤
      stepCost η β * raw η β R A k := by
  apply le_of_tendsto (G.deviation_limit _)
  filter_upwards [eventually_ge_atTop (k+r)] with n hn
  have he : inBox n 0 (projection R r A (k+1) - projection R r A k) =
      ptrA (stage R A (edges n) (n+1-r) (k+1) - stage R A (edges n) (n+1-r) k) := by
    rw [← ptrAL_apply,map_sub,ptrAL_apply,ptrAL_apply,← projection_inBox R A _ (by omega),
      ← projection_inBox R A _ (by omega)]
    simp only [inBox,Submodule.coe_sub,toMat_sub]
  rw [he,chainH]
  exact (deviation_le _ _ _ (η.HZ_conjTranspose _ _)).trans
    ((thermal_ptr η β _).trans (stage_increment η β R A (by unfold edges; omega) (by omega)))

theorem packet_increment (k : ℕ) (p : ℝ) (W : ℕ) :
    ‖G.equilibrium.packet p W (G.form.embed (projection R r A (k+1) - projection R r A k))‖ ≤
      G.packetFactor (k+1+r) * (stepCost η β * raw η β R A k) :=
  (G.packet_of_supported ((projection_support R A (k+1)).sub
    ((projection_support R A k).grow (by omega))) p W).trans
    (mul_le_mul_of_nonneg_left (G.projection_increment R A k) (Real.sqrt_nonneg _))

/-- Summing a pointwise bound for increments suffices for all packet
lengths, including lengths much larger than the support of the test. -/
theorem packet_tail {V : ℕ → G.form.H} {x : G.form.H} {b : ℕ → ℝ}
    (h : Tendsto V atTop (𝓝 x)) (hb : Summable b) (k : ℕ)
    (p : ℝ) (W : ℕ)
    (hd : ∀ j, ‖G.equilibrium.packet p W (V (j+1) - V j)‖ ≤ b j) :
    ‖G.equilibrium.packet p W (x - V k)‖ ≤ ∑' j, b (j+k) := by
  let f (j : ℕ) := G.equilibrium.packet p W (V (j+k))
  have ht := ((G.equilibrium.packet p W).continuous.continuousAt.tendsto.comp
    ((h.comp (tendsto_add_atTop_nat k)).sub (tendsto_const_nhds (x := V k)))).norm
  apply le_of_tendsto ht
  filter_upwards with n
  change ‖G.equilibrium.packet p W (V (n+k) - V k)‖ ≤ _
  have he : ∑ i ∈ Finset.range n, (f (i+1)-f i) =
      G.equilibrium.packet p W (V (n+k)-V k) := by
    rw [Finset.sum_range_sub,map_sub]
    simp only [f,zero_add]
  rw [← he]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun i => b (i+k)) ?_).trans
    (((summable_nat_add_iff k).mpr hb).sum_le_tsum _ (fun i _ => (norm_nonneg _).trans (hd _))))
  intro i _
  unfold f
  rw [← map_sub,show i+1+k=i+k+1 by omega]
  exact hd _

end GibbsLimit
end Kpz.ThermalTransport
