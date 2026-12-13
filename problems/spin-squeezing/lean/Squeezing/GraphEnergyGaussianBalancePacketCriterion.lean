module

public import Squeezing.GraphEnergyGaussianBalancePacketAccuracy

@[expose] public section

/-!
# An exact criterion for a coherent thermal packet

Under the fourth moment and torque bounds, convergence of the entire
canonical thermal packet on every fixed time interval is equivalent to
growth of the spin length in units of the square root of volume. Even
the existence of an approximation by physical matrices forces this
growth. The sufficient condition also covers increasing intervals.
-/

noncomputable section
namespace Squeezing.GraphEnergy.Gaussian.Balance
open ChainOperators GuardHilbert HybridCasimir HybridGibbs Conjecture Thermal MeanField Sharp
  Mixed MixedNoise Velocity.Pointer SpinTraces OAT
open scoped InnerProductSpace


open RotationSpectrum TowerIdentity Ward GraphDynamics Filter
open scoped Topology

open Finset GibbsSymmetry RotationSpectrum.Radius
namespace Packet
variable {N : ℕ} {w : Magnet N} {β a t R θ C : ℝ}
variable {n : ℕ → ℕ} {W : ∀ i, Magnet (n i)} {b A u : ℕ → ℝ}

variable {B v : ℝ}


theorem sufficient (hn : Tendsto n atTop atTop)
    (hb : Tendsto b atTop (𝓝 β)) (ha : Tendsto A atTop (𝓝 a)) (hβ : 0 < β) (ha' : 0 < a)
    (hq : ∀ᶠ i in atTop, (W i).Q = jz (n i))
    (hA : ∀ᶠ i in atTop, (W i).A = Spin.plane (n i) 1)
    (hB : ∀ᶠ i in atTop, Budget (W i) (b i) (A i) B)
    (h : WindowEscape W b u) : UniformPacket W b A u := by
  intro ε hε
  have ht := mul_pos hβ ha'
  obtain ⟨R,hR,hR'⟩ := threshold ht (resource β a B) hε
  have hh := angle_continuous ht (hb.mul ha) (window_limit hb ha ht B hR h)
  filter_upwards [hn.eventually (eventually_gt_atTop 0),hb.eventually_const_lt hβ,
    ha.eventually_const_lt ha',hq,hA,hB,hh.eventually_lt_const hR']
    with i hi hi' hj hq' hA' hB' hc
  intro s t ht'
  exact s.accurate hq' hi' hj hi (hB'.fit s hq' hA' hi hi' hj hR ht') hc

theorem Escapes.fixed (h : Escapes W b) (t : ℝ) :
    WindowEscape W b (fun _ => t) :=
  fun R hR => h (R*(1+t^2)) (by positivity)

theorem realizable_iff (hn : Tendsto n atTop atTop)
    (hb : Tendsto b atTop (𝓝 β)) (ha : Tendsto A atTop (𝓝 a)) (hβ : 0 < β) (ha' : 0 < a)
    (hq : ∀ᶠ i in atTop, (W i).Q = jz (n i))
    (hA : ∀ᶠ i in atTop, (W i).A = Spin.plane (n i) 1)
    (hB : ∀ᶠ i in atTop, Budget (W i) (b i) (A i) B) :
    Realizable W b A ↔ Escapes W b := by
  refine ⟨necessary hn hq (mul_pos hβ ha') (hb.mul ha),fun h => ?_⟩
  exact (sufficient hn hb ha hβ ha' hq hA hB (h.fixed 0)).realizable hn

theorem packet_iff (hn : Tendsto n atTop atTop)
    (hb : Tendsto b atTop (𝓝 β)) (ha : Tendsto A atTop (𝓝 a)) (hβ : 0 < β) (ha' : 0 < a)
    (hq : ∀ᶠ i in atTop, (W i).Q = jz (n i))
    (hA : ∀ᶠ i in atTop, (W i).A = Spin.plane (n i) 1)
    (hB : ∀ᶠ i in atTop, Budget (W i) (b i) (A i) B) :
    (∀ t : ℝ, UniformPacket W b A (fun _ => t)) ↔ Escapes W b := by
  refine ⟨fun h => ?_,fun h t => sufficient hn hb ha hβ ha' hq hA hB (h.fixed t)⟩
  exact (realizable_iff hn hb ha hβ ha' hq hA hB).mp ((h 0).realizable hn)

theorem fixed_packet_iff (hn : Tendsto n atTop atTop)
    (hb : Tendsto b atTop (𝓝 β)) (ha : Tendsto A atTop (𝓝 a)) (hβ : 0 < β) (ha' : 0 < a)
    (hq : ∀ᶠ i in atTop, (W i).Q = jz (n i))
    (hA : ∀ᶠ i in atTop, (W i).A = Spin.plane (n i) 1)
    (hB : ∀ᶠ i in atTop, Budget (W i) (b i) (A i) B) (t : ℝ) :
    UniformPacket W b A (fun _ => t) ↔ Escapes W b := by
  refine ⟨fun h => ?_,fun h => sufficient hn hb ha hβ ha' hq hA hB (h.fixed t)⟩
  exact (realizable_iff hn hb ha hβ ha' hq hA hB).mp (h.realizable hn)

end Packet


end Squeezing.GraphEnergy.Gaussian.Balance
