import Kpz.ThermalTransport.PacketApprox

/-!
# Finite-register bounds produce local packet witnesses

The only error terms here concern a matrix unit on the register
alone. They do not depend on the physical test, the number of
previous sweeps or its list of auxiliary representations.
-/

noncomputable section
open Matrix Filter Kpz.Setting Kpz.Rows Kpz.Lax Kpz.Yangian Kpz.CurrentBound Kpz.ThermalState
open scoped Matrix.Norms.L2Operator Topology InnerProduct

namespace Kpz.ThermalTransport.GibbsLimit
open Auxiliary

variable {d s b : ℕ} [NeZero d] {η : Bond d} {β M ε : ℝ}
    {G : GibbsLimit η β} {q : One d} {S : Set (Loc d)} {L U : ℕ}
    {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]
    {R : Gate α d}

/-- The physical current with its normalization as a local operator. -/
def testCurrent (G : GibbsLimit η β) (q : One d) :=
  (((Real.sqrt (G.susceptibility q))⁻¹:ℝ):ℂ) • spinCurrent η q

theorem testCurrent_embed (G : GibbsLimit η β) (q : One d) :
    G.form.embed (G.testCurrent q) = G.normalizedCurrent q := by
  rw [testCurrent,map_smul,normalizedCurrent]

theorem testCurrent_supported (G : GibbsLimit η β) (q : One d) :
    Supported (G.testCurrent q) 1 := by
  apply Supported.smul
  exact HL_mono (Iv_subset (by omega) (by norm_num)) (emb_mem 0 (η.jcur2 q))

theorem testCurrent_bound (G : GibbsLimit η β) (q : One d) :
    Test 1 ‖boxMatrix 1 (G.testCurrent q)‖ (G.testCurrent q) :=
  ⟨G.testCurrent_supported q,le_rfl⟩

theorem current_packet (G : GibbsLimit η β) (q : One d) (p : ℝ) (W : ℕ) :
    ‖G.equilibrium.packet p W (G.normalizedCurrent q)‖ ≤
      G.packetFactor 1 * ‖boxMatrix 1 (G.testCurrent q)‖ := by
  rw [← G.testCurrent_embed]
  exact (G.packet_of_supported (G.testCurrent_supported q) p W).trans
    (mul_le_mul_of_nonneg_left ((G.testCurrent_bound q).thermal G) (Real.sqrt_nonneg _))

namespace Row

variable (A : G.Row R) (T : Train η R)

theorem forward_step (hs : Summable (weightedStep η β R))
    (hb : b+1 ≤ s^2*L)
    (he : G.packetFactor (1+U*L+2) * M * registerTail η β R b ≤ (s^2:ℕ)*ε)
    (hS : ∀ v ∈ S, ∀ r, finiteSweep R v r ∈ S) :
    G.LocalStep S M ε L U (s^2) A.op := by
  intro B hu v hv ht
  have h₀ := ht.nonneg
  have hl : b+1+(1+B*L) ≤ 1+(B+s^2)*L := by rw [add_mul]; omega
  refine ⟨_,hS v hv (b+1+(1+B*L)),
    (finiteSweep_test R (ht.grow (by omega))).grow hl,fun p W => ?_⟩
  have hf := G.packetFactor_mono (show 1+B*L+2 ≤ 1+U*L+2 by gcongr; omega)
  exact (A.forward_packet hs ht b p W).trans
    ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hf h₀)
      (registerTail_nonneg _ _ _ _)).trans he)

theorem backward_step (hi : ∀ x, ‖A.op x‖ = ‖x‖) (hs : Summable (reverseWeight η β R))
    (hb : b+1 ≤ s^2*L)
    (he : G.packetFactor (1+U*L+2) * (T.price β*M) *
      (reverseTail η β R (b+1)+reverseTail η β R b) ≤ (s^2:ℕ)*ε)
    (hS : ∀ v ∈ S, ∀ r, finiteReverse R v r ∈ S) :
    G.LocalStep S M ε L U (s^2) (A.op†) := by
  intro B hu v hv ht
  have hl : b+1+(1+B*L) ≤ 1+(B+s^2)*L := by rw [add_mul]; omega
  refine ⟨_,hS v hv (b+1+(1+B*L)),
    (finiteReverse_test R (ht.grow (by omega))).grow hl,fun p W => ?_⟩
  have hf := G.packetFactor_mono (show 1+B*L+2 ≤ 1+U*L+2 by gcongr; omega)
  exact (A.reverse_packet T hi hs ht b p W).trans
    ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hf
      (mul_nonneg (T.price_nonneg _) ht.nonneg))
      (add_nonneg (reverseTail_nonneg _ _ _ _) (reverseTail_nonneg _ _ _ _))).trans he)

end Row

namespace PhysicalCut

theorem steps (C : G.PhysicalCut q) (T : Train η R)
    (h : ∀ a, Tendsto (fun n => G.form.embed (finiteSweep R a n)) atTop
      (𝓝 (C.T (G.form.embed a))))
    {K c l : ℝ} (ha : R.Absorbs K c l) (hi : SuffixDecay R K c l) (hc : 0 < c) (hl : 0 < l)
    (hb : b+1 ≤ s^2*L)
    (h₁ : G.packetFactor (1+U*L+2) * M * registerTail η β R b ≤ (s^2:ℕ)*ε)
    (h₂ : G.packetFactor (1+U*L+2) * (T.price β*M) *
      (reverseTail η β R (b+1)+reverseTail η β R b) ≤ (s^2:ℕ)*ε)
    (hS : ∀ v ∈ S, ∀ r, finiteSweep R v r ∈ S)
    (hS' : ∀ v ∈ S, ∀ r, finiteReverse R v r ∈ S) :
    G.LocalStep S M ε L U (s^2) C.T ∧ G.LocalStep S M ε L U (s^2) (C.T†) :=
  ⟨(C.row h).forward_step (weightedStep_summable η β ha hc hl) hb h₁ hS,
    (C.row h).backward_step T ((fresh_of_absorbs η β ha hc hl).buffered.isometry T G _)
      (reverseWeight_summable η β hi hc hl) hb h₂ hS'⟩

end PhysicalCut
end Kpz.ThermalTransport.GibbsLimit
