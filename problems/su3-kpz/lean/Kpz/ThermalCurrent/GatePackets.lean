import Kpz.ThermalCurrent.GateBounds
import Kpz.ThermalCurrent.UniformPacket

/-!
# Packet norms from an arbitrary family of spin-preserving gates

A singleton spin loss of order at least s⁻² and a register spin of
operator norm O(s) give the required packet norm. The other intervals
need only be contractive. This step uses neither a formula for a gate
nor relations between gates of different sizes.
-/


noncomputable section

open Matrix Finset Kpz.Lax Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.ThermalState
open Kpz.LaxFamily Kpz.ThermalTransport.Auxiliary Kpz.Yangian
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.ThermalCurrent

variable {α : Type} [Fintype α] [DecidableEq α]
    {N d n : ℕ} {G : LieAlg N} {V : Rep G (Fin d)}

open Filter Topology Kpz.ThermalTransport Kpz.ThermalState.Block ScalarBlock

variable [NeZero d] {η : Bond d} {β : ℝ} {v : Fin N → ℝ}
    {ι : ℕ → Type} [∀ s, Fintype (ι s)] [∀ s, DecidableEq (ι s)] [∀ s, Nonempty (ι s)]
    {A : ∀ s, Rep G (ι s)} {R : ∀ s, 1 ≤ s → Gate (ι s) d}


/-- The one-site condition is required only at sufficiently large
width. Every other block may have zero spin loss. -/
def SingletonLoss (η : Bond d) (β : ℝ) (V : Rep G (Fin d)) (v : Fin N → ℝ)
    (A : ∀ s, Rep G (ι s)) (R : ∀ s, 1 ≤ s → Gate (ι s) d) : Prop :=
  ∃ c Z : ℝ, 0 < c ∧ ∀ᶠ s : ℕ in atTop, ∀ hs : 1 ≤ s,
    Nonempty (SpinInput η V v (A s) (R s hs)) ∧ ‖(A s).act v‖ ≤ Z*s ∧
      c ≤ (s:ℝ)^2 * (1 - ‖through η β (R s hs) ((A s).act v) 0‖^2)

namespace GateBounds

theorem gap_singleton {c : ℝ} {s : ℕ} {e : ℕ → ℂ} (L : Law)
    (hc : 0 < c) (hl : c ≤ (s:ℝ)^2 * (1 - ‖e 0‖^2)) :
    Gap L e ((s:ℝ)^2) (2 / (c * L.w 0)) := by
  have hw := L.wpos 0
  unfold Gap
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  nlinarith only [mul_le_mul_of_nonneg_right hl hw.le]

variable {g : GibbsLimit η β} {H : ℕ → g.PhysicalCut (V.act v)}

theorem packet (hp : 0 < g.susceptibility (V.act v))
    (he : ∀ s hs, Summable (weightedStep η β (R s hs)))
    (hl : SingletonLoss η β V v A R)
    (hH : ∀ s hs, Realizes (R s hs) ((A s).act v) (H s)) :
    ∃ B : ℝ, 0 < B ∧ ∀ s : ℕ, 1 ≤ s → ∀ k W,
      ‖g.equilibrium.packet k W (H s).b‖ ≤ B*(s:ℝ)^2 := by
  obtain ⟨T⟩ := scale_exists η β
  let L := law η β T
  obtain ⟨c,Z,hc,h⟩ := hl
  let D := 2 / (c * L.w 0)
  have hd : 0 < D := div_pos (by norm_num) (mul_pos hc (L.wpos _))
  refine packet_prefix (B := Real.sqrt (2 * (Z^2/g.susceptibility (V.act v)) *
    (L.widthMoment 1 + D * L.c⁻¹))) (fun s hs => (hH s hs).packet_fixed hp (he s hs)) ?_
  filter_upwards [h,eventually_ge_atTop 1] with s ha hs k W
  obtain ⟨⟨B⟩,hb,hg⟩ := ha hs
  have hs' : 1 ≤ (s:ℝ) := by exact_mod_cast hs
  have he' := zero_lt_one.trans_le hs'
  have ha := B.observed_packet (hH s hs) (fresh (he s hs)) hp T
    (gap_singleton L hc hg) (by positivity) hd k W
  simpa only [one_mul,one_pow,mul_one] using
    FamilySize.packet_size (Λ := 1) L hs' hd hp (norm_nonneg _) hb
      (by simpa only [one_mul] using ha)

end GateBounds
end Kpz.ThermalCurrent
