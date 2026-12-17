import Kpz.ThermalCurrent.FamilyGap
import Kpz.ThermalCurrent.CurrentFactor

/-!
# A packet bound uniform over the whole Brillouin zone

For an auxiliary spin of size s the equilibrium packet has norm at
most a constant times s². This holds for any rapidity bounded by Λs
with Λ fixed, in particular for the slow and fast rows.
-/


noncomputable section

open Matrix Finset Kpz.Lax Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.ThermalState
open Kpz.LaxFamily Kpz.ThermalTransport.Auxiliary Kpz.Yangian
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.ThermalCurrent

variable {α : Type} [Fintype α] [DecidableEq α]
    {N d n : ℕ} {G : LieAlg N} {V : Rep G (Fin d)}

open Filter Topology Kpz.ThermalState.Block Kpz.ThermalTransport ScalarBlock


variable {S : Kpz.LaxFamily.Setting N d} {ι : ℕ → Type}
    [∀ j, Fintype (ι j)] [∀ j, DecidableEq (ι j)] {s : ℕ} (F : LaxData S ι)
    (h₁ : F.R1) (hs : 1 ≤ s) (u : ℝ)


namespace FamilySize

variable {F} {H : FamilySize F} {Λ : ℝ}


def packetCost (H : FamilySize F) (v : Fin N → ℝ) (L : Law) (D χ Λ : ℝ) :=
  Real.sqrt (2 * (H.spinCost v ^ 2 / χ) * (L.widthMoment 1 + D * Λ^2 * L.c⁻¹)) + 1

theorem packetCost_pos (H : FamilySize F) (v : Fin N → ℝ) (L : Law) (D χ Λ : ℝ) :
    0 < H.packetCost v L D χ Λ :=
  add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) one_pos

theorem packet_size {x a s D χ Λ Z : ℝ} (L : Law)
    (hs : 1 ≤ s) (hd : 0 < D) (hp : 0 < χ) (ha : 0 ≤ a) (hb : a ≤ Z * s)
    (hx : x^2 ≤ 2 * (a^2/χ) * (L.widthMoment 1 + D * (Λ*s)^2 * L.c⁻¹)) :
    x ≤ Real.sqrt (2 * (Z^2/χ) * (L.widthMoment 1 + D * Λ^2 * L.c⁻¹)) * s^2 := by
  have hc := L.cpos
  have hw := moment_nonneg L 1
  have he := zero_lt_one.trans_le hs
  have hm := le_mul_of_one_le_right hw (one_le_pow₀ hs (n := 2))
  rw [← Real.sqrt_sq (sq_nonneg s), ← Real.sqrt_mul (by positivity)]
  apply Real.le_sqrt_of_sq_le
  refine hx.trans ?_
  calc
    _ ≤ 2 * ((Z*s)^2/χ) *
        (L.widthMoment 1 * s^2 + D * (Λ*s)^2 * L.c⁻¹) := by gcongr
    _ = _ := by ring

variable [NeZero d] [Nonempty (ι s)] {η : Bond d} {β : ℝ} {g : GibbsLimit η β}
    {v : Fin N → ℝ} {C : g.PhysicalCut (S.V.act v)} {D : ℝ}

theorem Good.packet (h : H.Good s) (hκ : 0 < F.κ) (h₅ : F.R5)
    (hp : 0 < g.susceptibility (S.V.act v)) (T : Scale (Z η β))
    (hΛ : 1 ≤ Λ) (hu : u^2 ≤ (Λ*s)^2)
    (hd : H.gapCost (law η β T) ≤ D) {h₁ : F.R1} {hs : 1 ≤ s}
    (B : SpinInput η S.V v (F.aux s) (laxGate F h₁ s hs u))
    (hC : Realizes (laxGate F h₁ s hs u) ((F.aux s).act v) C)
    (k : ℝ) (W : ℕ) :
    ‖g.equilibrium.packet k W C.b‖ ≤
      H.packetCost v (law η β T) D (g.susceptibility (S.V.act v)) Λ * s^2 := by
  have hs' : 1 ≤ (s:ℝ) := by exact_mod_cast hs
  have hsw := pow_le_pow_left₀ h.size.le (le_mul_of_one_le_left h.size.le hΛ) 2
  have hw := (sq_pos_of_pos h.size).trans_le hsw
  have hg := h.gap u hκ hsw hu β _ hd B
  have hD := (gapCost_pos hκ _).trans_le hd
  have he := B.observed_packet hC (lax_fresh F h₁ hs u η β h₅) hp T hg hw hD k W
  unfold packetCost
  rw [add_mul,one_mul]
  exact le_add_of_le_of_nonneg
    (packet_size _ hs' hD hp (norm_nonneg _) (h.spin v) he) (sq_nonneg _)

end FamilySize
end Kpz.ThermalCurrent
