import Kpz.ThermalTransport.BufferLength

/-!
# Localization of products of thermal sweeps

A pair of uniform estimates on a single register suffices for
localization at arbitrary polynomial accuracy. In particular no bound
on the size of a product of registers is required.
-/

noncomputable section
open Filter Real Kpz.Setting Kpz.Yangian Kpz.Rows Kpz.Lax Kpz.ThermalState
open scoped Topology InnerProduct Matrix.Norms.L2Operator

namespace Kpz.ThermalTransport

variable {d P N U L s : ℕ} [NeZero d] {η : Bond d} {β M K : ℝ}
    {G : GibbsLimit η β} {q : One d} {S : Set (Loc d)}

theorem bufferLength_poly (hK : 0 < K) (P N : ℕ) :
    ∀ᶠ U : ℕ in atTop, bufferLength K P N U ≤ U^3 := by
  have ht := tendsto_natCast_atTop_atTop (R := ℝ)
  let A := 2*K*((2*P+N+3:ℕ):ℝ)
  filter_upwards [ht.eventually (eventually_ge_atTop (4*A+1))] with U hU
  change 4*A+1 ≤ (U:ℝ) at hU
  have hA : 0 < A := by dsimp [A]; positivity
  have h : 1 ≤ (U:ℝ) := by linarith
  have hlog : 0 < log (2*U) := log_pos (by linarith)
  have hlog' := (log_le_sub_one_of_pos (by positivity : 0 < 2*(U:ℝ))).trans
    (sub_le_self _ zero_le_one)
  apply (Nat.cast_le (α := ℝ)).mp
  rw [Nat.cast_pow]
  refine (bufferLength_bound hK P N U).trans ?_
  calc
    _ ≤ A * (2*U)^2 + 1 := by gcongr
    _ ≤ (4*A+1)*(U:ℝ)^2 := by nlinarith
    _ ≤ (U:ℝ)*(U:ℝ)^2 := by gcongr
    _ = _ := by ring

namespace GibbsLimit

private theorem packetFactor_poly (h : 4 ≤ (U:ℝ)) (h₁ : (G.margin:ℝ) ≤ U)
    (h₂ : G.tailMass ≤ U) (h₃ : L ≤ U^3) :
    G.packetFactor (1+U*L+2) ≤ (U:ℝ)^4 := by
  have hl : (L:ℝ) ≤ (U:ℝ)^3 := by exact_mod_cast h₃
  have ht : 1 ≤ (U:ℝ)^4 := one_le_pow₀ (by linarith)
  have hu : (U:ℝ) ≤ (U:ℝ)^4 := le_self_pow₀ (by linarith) (by decide)
  rw [packetFactor, sqrt_le_iff]
  push_cast
  refine ⟨by positivity,?_⟩
  calc
    _ ≤ 4 * (U:ℝ) * (1+U*(U:ℝ)^3+2) + 1 + U := by gcongr
    _ ≤ 18 * (U:ℝ)^5 := by
      have h4 : 1+(U:ℝ)*(U:ℝ)^3+2 ≤ 4*(U:ℝ)^4 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg (α := ℝ) U),
        le_self_pow₀ (show 1 ≤ (U:ℝ) by linarith) (by decide : 5 ≠ 0)]
    _ ≤ (U:ℝ)^3 * (U:ℝ)^5 := by
      have : 18 ≤ (U:ℝ)^3 := le_trans (by norm_num : (18:ℝ) ≤ 4^3)
        (pow_le_pow_left₀ (by norm_num) h 3)
      gcongr
    _ = _ := by ring

namespace PhysicalCut

/-- The register hypothesis is on finite matrices only. The action
and isometry conditions identify the resulting channel with the row
in the transport problem. -/
def RegisterBound (C : G.PhysicalCut q) (S : Set (Loc d)) (K : ℝ) (P s : ℕ) : Prop :=
  (∀ x, ‖C.T x‖ = ‖x‖) ∧
  ∃ (α : Type) (_ : Fintype α) (_ : DecidableEq α) (_ : Nonempty α)
    (R : Gate α d) (T : Train η R),
    (∀ a, Tendsto (fun n => G.form.embed (finiteSweep R a n)) atTop
      (𝓝 (C.T (G.form.embed a)))) ∧
    T.price β ≤ K ∧
    BufferDecay K P s (weightedStep η β R) ∧ BufferDecay K P s (reverseWeight η β R) ∧
    (∀ v ∈ S, ∀ r, finiteSweep R v r ∈ S) ∧
    (∀ v ∈ S, ∀ r, finiteReverse R v r ∈ S)

private theorem poly_error (hU : 4 ≤ (U:ℝ)) (hs : 1 ≤ s) (N : ℕ) :
    (U:ℝ)^4 * ((U:ℝ) * U) * (((U:ℝ)^(N+7))⁻¹ + ((U:ℝ)^(N+7))⁻¹) ≤
      ((s^2:ℕ):ℝ) * ((U:ℝ)^N)⁻¹ := by
  have hu : 0 < (U:ℝ) := by linarith
  have h₁ : 1 ≤ (s:ℝ)^2 := one_le_pow₀ (by exact_mod_cast hs)
  rw [Nat.cast_pow,pow_add]
  field_simp
  nlinarith

/-- Both orientations of every row admit witnesses whose errors sum to
at most U^(1-N) over a list of total cost at most U. -/
theorem steps_uniform {C : ℕ → G.PhysicalCut q} (hK : 0 < K)
    (h : ∀ s, 1 ≤ s → (C s).RegisterBound S K P s) (N : ℕ) (hM : 0 ≤ M) :
    ∀ᶠ U : ℕ in atTop, StepBounds C S M (((U:ℝ)^N)⁻¹) (bufferLength K P (N+7) U) U := by
  have ht := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [ht.eventually (eventually_ge_atTop 4),
    ht.eventually (eventually_ge_atTop (G.margin:ℝ)), ht.eventually (eventually_ge_atTop G.tailMass),
    ht.eventually (eventually_ge_atTop K), ht.eventually (eventually_ge_atTop M),
    ht.eventually (eventually_ge_atTop (bufferConstant K P)),
    bufferLength_poly hK P (N+7)] with U hU h₁ h₂ h₃ h₄ h₅ hl s hs hu
  change 4 ≤ (U:ℝ) at hU
  change K ≤ (U:ℝ) at h₃
  change M ≤ (U:ℝ) at h₄
  obtain ⟨hi,α,i,j,l,R,T,ha,hp,hf,hr,hS,hS'⟩ := h s hs
  have hu' : 1 ≤ U := by exact_mod_cast (show 1 ≤ (U:ℝ) by linarith)
  let L := bufferLength K P (N+7) U
  let b := s^2 * L - 1
  have hL : 0 < L := bufferLength_pos hK _ _ hu'
  have hb : b+1 = s^2 * L := Nat.sub_add_cancel (show 0 < s^2 * L by positivity)
  have hfs := hf.summable hK hs (weightedStep_nonneg _ _ _)
  have hrs := hr.summable hK hs (reverseWeight_nonneg _ _ _)
  have hft : registerTail η β R b ≤ ((U:ℝ)^(N+7))⁻¹ := hf.tail hfs hK hs hu h₅ hb.ge
  have hrt : reverseTail η β R b ≤ ((U:ℝ)^(N+7))⁻¹ := hr.tail hrs hK hs hu h₅ hb.ge
  have hrt' : reverseTail η β R (b+1) ≤ ((U:ℝ)^(N+7))⁻¹ :=
    hr.tail hrs hK hs hu h₅ (hb.ge.trans (Nat.le_succ _))
  have hG := packetFactor_poly (G := G) hU h₁ h₂ hl
  have ht₀ := T.price_nonneg β
  have hpr := hp.trans h₃
  have hfr := registerTail_nonneg η β R b
  have hrr := add_nonneg (reverseTail_nonneg η β R (b+1)) (reverseTail_nonneg η β R b)
  refine ⟨(GibbsLimit.PhysicalCut.row _ ha).forward_step hfs hb.le ?_ hS,
    (GibbsLimit.PhysicalCut.row _ ha).backward_step T hi hrs hb.le ?_ hS'⟩
  · refine le_trans ?_ (poly_error hU hs N)
    have h₆ : M ≤ (U:ℝ)*U := by nlinarith
    have h₇ := hft.trans (le_add_of_nonneg_right (by positivity : 0 ≤ ((U:ℝ)^(N+7))⁻¹))
    gcongr
  · refine le_trans ?_ (poly_error hU hs N)
    gcongr

end PhysicalCut
end GibbsLimit
end Kpz.ThermalTransport
