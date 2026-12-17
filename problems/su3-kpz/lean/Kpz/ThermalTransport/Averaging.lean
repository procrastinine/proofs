import Kpz.ThermalTransport.FiniteEstimate

/-!
# Averaging a current by successive thermal rows

Combining the bounds on the register, the cut and the finite interval
gives the packet estimate for the physical current. The constants in
these three estimates can be chosen independently.
-/

noncomputable section
open Filter Real Kpz.Setting Kpz.Yangian Kpz.ThermalCurrent
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator

namespace Kpz.ThermalTransport.GibbsLimit
open PhysicalCut

variable {d e P : ℕ} [NeZero d] {η : Bond d} {β A K D F : ℝ}
    {G : GibbsLimit η β} {q : One d} {S : Set (Loc d)} {C : ℕ → G.PhysicalCut q}

/-- The finite-interval estimate is tested only on the original
symmetry class. Exact commutation is used only when moving the
previous averaging product across the pairing. -/
theorem physicalPackets_of_finite (hK : 0 < K)
    (hR : ∀ s, 1 ≤ s → (C s).RegisterBound S K P s)
    (hS : AverageClosed S) (hv : Test 1 A (G.testCurrent q)) (hvS : G.testCurrent q ∈ S)
    (hm : ∀ s t, 1 ≤ s → 1 ≤ t → Commute (C s).T (C t).T)
    (hb : ∀ k s, 1 ≤ s → ∀ᶠ W in atTop,
      ‖G.equilibrium.packet k W (C s).b‖ ≤ F * (s:ℝ)^2)
    (hD : 1 ≤ D) (hf : ∀ᶠ U : ℕ in atTop, FiniteEstimate C S A K P (loss D e U) e U) :
    G.PhysicalPackets q := by
  let M := max 2 ((G.packetFactor 1 * ‖boxMatrix 1 (G.testCurrent q)‖)^2)
  have hM : 2 ≤ M := le_max_left ..
  have hx : ∀ k, ∀ᶠ W in atTop, ‖G.equilibrium.packet k W (G.normalizedCurrent q)‖^2 ≤ M :=
    fun k => Eventually.of_forall fun W =>
      (pow_le_pow_left₀ (norm_nonneg _) (G.current_packet q k W) 2).trans (le_max_right ..)
  let E := max (max 1 F) (max (D * (sqrt M+1)) (sqrt (2*lengthFactor K P 11)))
  have hE : 1 ≤ E := (le_max_left _ F).trans (le_max_left ..)
  have hF : F ≤ E := (le_max_right 1 _).trans (le_max_left ..)
  have he : D*(sqrt M+1) ≤ E := (le_max_left ..).trans (le_max_right ..)
  have hL : 2*lengthFactor K P 11 ≤ E^2 :=
    (Real.sqrt_le_iff.mp ((le_max_right ..).trans (le_max_right ..) :
      sqrt (2*lengthFactor K P 11) ≤ E)).2
  refine ⟨E,M,e+1,hE,hM,hx,?_⟩
  have ht := tendsto_natCast_atTop_atTop (R := ℝ)
  obtain ⟨V₀,h₀⟩ := eventually_atTop.mp (steps_uniform hK hR 4 hv.nonneg)
  obtain ⟨V₁,h₁⟩ := eventually_atTop.mp (bufferLength_small hK P 11)
  filter_upwards [hf,eventually_ge_atTop 2,eventually_ge_atTop G.margin,
    (tendsto_log_atTop.comp ht).eventually (eventually_ge_atTop 1),
    ht.eventually (eventually_ge_atTop (1+(sqrt M+1)*G.lagConstant A + sqrt M)),
    eventually_ge_atTop V₀, eventually_ge_atTop V₁]
    with U h hU hg hl hbig hs hl'
  change 1 ≤ log (U:ℝ) at hl
  refine ⟨C,fun k s h₁ => (hb k s h₁).mono (fun W hw => hw.trans
    (mul_le_mul_of_nonneg_right hF (sq_nonneg _))),?_⟩
  apply LocalEstimate.estimate _ hm hx
  refine h.localEstimate (fun V hV => h₀ V (hs.trans hV)) hS hv hvS hU hg
    (fun V hV => h₁ V (hl'.trans hV)) (by linarith)
    (one_le_mul_of_one_le_of_one_le hD (one_le_pow₀ hl)) ?_ (Nat.le_succ e) hbig ?_
  · rw [loss, loss,mul_right_comm]
    have hE' : 0 ≤ E := by linarith
    gcongr
    omega
  · have ha := bufferLength_log hK P 11 hU hl (le_refl 8)
    rw [loss,mul_pow]
    calc
      _ ≤ 2 * (lengthFactor K P 11 * log (U:ℝ)^2) := by linarith
      _ = 2 * lengthFactor K P 11 * log (U:ℝ)^2 := by ring
      _ ≤ _ := mul_le_mul hL (pow_le_pow_left₀ (by linarith)
        (le_self_pow₀ hl (by omega)) 2) (by positivity) (sq_nonneg _)

end Kpz.ThermalTransport.GibbsLimit
