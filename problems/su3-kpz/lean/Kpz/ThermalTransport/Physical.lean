import Kpz.ThermalTransport.Family
import Kpz.ThermalCurrent.Packet
import Kpz.ThermalCurrent.BlockResponse

/-!
# Physical estimates imply the momentum hypotheses of thermal transport

All tests here are made in the centered Gibbs Hilbert space with finite
Fourier sums. The previous gain can be used at every finite length.
Only estimates at large lengths are needed for the conclusion. For the
lower bound, the overlap is the usual Fourier series of static
current-spin correlations.
-/

noncomputable section

open Filter MeasureTheory Kpz.Setting Kpz.Yangian Kpz.ThermalCurrent
open scoped Topology InnerProductSpace

namespace Kpz.ThermalTransport

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Absolute summability of the static correlations suffices for a
physical pairing to have its Fourier limit. -/
theorem Equilibrium.static_limit (E : Equilibrium H) {v w : H}
    (hs : Summable (fun m => ⟪v,E.T m w⟫_ℂ)) (k : ℝ) :
    Tendsto (fun N => ⟪E.packet k N v,E.packet k N w⟫_ℂ)
      atTop (𝓝 (E.phi v w k 0)) := by
  have h : Summable (fun m => ph k m * ⟪v,E.T m (E.U 0 w)⟫_ℂ) := by
    apply Summable.of_norm
    simpa only [E.time_zero,norm_mul,norm_ph,one_mul] using hs.norm
  simpa only [E.time_zero,E.packet_pair] using E.wave_limit_of_summable k 0 h

namespace GibbsLimit

variable {d : ℕ} [NeZero d] {η : Bond d} {β : ℝ}
    {G : GibbsLimit η β} {q : One d}

namespace PhysicalCut

variable (R : ℕ → G.PhysicalCut q)

/-- The mixed estimate with test length t², before taking the momentum
limit. The packet length W used to resolve the Fourier variable is
independent of the test length. -/
def Estimate (M D : ℝ) (e U : ℕ) : Prop :=
  ∀ (P : List (ℕ × ℕ)) (a N s t : ℕ), Valid P → 1 ≤ a → 1 ≤ N → 1 ≤ s →
    1 ≤ t → 1 + cost P ≤ U → a^2 * N ≤ U → s ≤ U → t ≤ s →
    (∀ θ W, ‖G.equilibrium.packet θ W (applied R P)‖^2 ≤ M / (a:ℝ)^2) →
    (1 + (cost P:ℝ)) * D^2 ≤ (t:ℝ)^2 →
    D * t ≤ s → D * (N:ℝ)^e ≤ s →
    ∀ n : ℕ, D ≤ n → n < N →
      ∀ k ε, 0 < ε → ∀ᶠ W in atTop, ‖⟪G.equilibrium.packet k W (applied R P),
        G.equilibrium.packet k W (((R s).T^n) (applied R P))⟫_ℂ‖ ≤
          D * (N:ℝ)^e / ((a:ℝ) * t) + (U:ℝ)⁻¹ + ε

variable {R}

theorem Estimate.packetBound {M D : ℝ} {e U : ℕ} (h : Estimate R M D e U)
    (A : G.Approximation (test R)) (hc : η.Conserves q) (hp : 0 < G.susceptibility q) :
    PacketBound (family A hc hp) M D e U := by
  intro P a N s t hg ha hn hs ht hb hu hsu hts hprev hsize h₁ h₂ n hn₁ hn₂ k
  have hi := (uniform_applied A hc hp P hprev).packet
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hbound := h P a N s t hg ha hn hs ht hb hu hsu hts hi hsize h₁ h₂ n hn₁ hn₂ k ε hε
  exact le_of_tendsto (pairing_limit A hc hp P s n k).norm
    ((field A k).seq.tendsto.eventually hbound)

end PhysicalCut

open PhysicalCut

/-- Physical estimates for upper transport, allowing the row family to
depend on the upper size cutoff. -/
def PhysicalPackets (G : GibbsLimit η β) (q : One d) : Prop :=
  ∃ (C M : ℝ) (e : ℕ), 1 ≤ C ∧ 2 ≤ M ∧
    (∀ k, ∀ᶠ W in atTop, ‖G.equilibrium.packet k W (G.normalizedCurrent q)‖^2 ≤ M) ∧
    ∀ᶠ U : ℕ in atTop, ∃ R : ℕ → G.PhysicalCut q,
      (∀ k s, 1 ≤ s → ∀ᶠ W in atTop,
        ‖G.equilibrium.packet k W (R s).b‖ ≤ C * (s:ℝ)^2) ∧
      Estimate R M (loss C e U) e U

theorem PhysicalPackets.packets (h : G.PhysicalPackets q)
    (hc : η.Conserves q) (hp : 0 < G.susceptibility q) :
    Packets (G.charge q hc hp).spectrum.I := by
  obtain ⟨C,M,e,hC,hM,hx,hU⟩ := h
  refine ⟨C,M,e,hC,hM,?_⟩
  filter_upwards [hU] with U h
  obtain ⟨R,hb,he⟩ := h
  obtain ⟨A⟩ := approximation (test R)
  refine ⟨domain A,ae_domain A,family A hc hp,fun k => ?_,fun k s hs => ?_,
    he.packetBound A hc hp⟩
  · exact le_of_tendsto ((G.resolves_current q k (field A k).seq).norm.pow 2)
      ((field A k).seq.tendsto.eventually (hx k))
  · exact le_of_tendsto (spin_limit A hc hp s k)
      ((field A k).seq.tendsto.eventually (hb k s hs))

/-- The input to the renewal argument in terms of physical correlations.
The rapidity parameter Λ can be fixed before the set of momenta is chosen. -/
def PhysicalResponses (G : GibbsLimit η β) (q : One d) (L : ℂ) : Prop :=
  ∃ c D : ℝ, 0 < c ∧ 0 < D ∧ ∀ᶠ Λ : ℝ in atTop, ∃ B r : ℝ,
    0 < B ∧ 0 < r ∧ ∃ (s₀ : ℕ) (R : ℕ → G.PhysicalCut q),
      ∀ᵐ k, ∀ s : ℕ, s₀ ≤ s → |k| * (s:ℝ)^2 ≤ r →
        (∀ᶠ W in atTop, ‖G.equilibrium.packet k W (R s).b‖ ≤ B * (s:ℝ)^2) ∧
        Summable (fun m => ⟪G.normalizedCurrent q,G.form.T m (R s).b⟫_ℂ) ∧
        Nonempty (BlockResponse L (G.equilibrium.phi (G.normalizedCurrent q) (R s).b k 0)
          s Λ c D)

theorem PhysicalResponses.responses {L : ℂ} (h : G.PhysicalResponses q L)
    (hc : η.Conserves q) (hp : 0 < G.susceptibility q) :
    Responses (G.charge q hc hp).spectrum.I L := by
  obtain ⟨c,D,hc₀,hd,hΛ⟩ := h
  refine ⟨c,D,hc₀,hd,?_⟩
  filter_upwards [hΛ] with Λ h
  obtain ⟨B,r,hB,hr,s₀,R,hk⟩ := h
  obtain ⟨A⟩ := approximation (test R)
  refine ⟨B,r,hB,hr,s₀,?_⟩
  filter_upwards [hk,ae_domain A] with k h hdom
  let z : domain A := ⟨k,hdom⟩
  refine ⟨(family A hc hp).F z,fun s hs hks => ?_⟩
  obtain ⟨hb,hsm,hr⟩ := h s hs hks
  refine ⟨(family A hc hp).cut z s,le_of_tendsto (spin_limit A hc hp s z)
    ((field A z).seq.tendsto.eventually hb),?_⟩
  have ht := (G.equilibrium.static_limit (v := G.normalizedCurrent q) (w := (R s).b)
    hsm k).comp (field A z).seq.tendsto
  rw [tendsto_nhds_unique (overlap_limit A hc hp s z) ht]
  exact hr

end GibbsLimit
end Kpz.ThermalTransport
