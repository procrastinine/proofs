import Kpz.ThermalCorrected.RegisterFamily
import Kpz.ThermalCurrent.VertexLaurentRawBound

/-!
# Size of the averaged amplitudes

The operators on the registers that remain after the average over the blocks are bounded in norm by the starting operator, and their Hilbert–Schmidt size decreases by a power of
the base with every block.
-/

noncomputable section
open Matrix Finset Filter Kpz.Lax Kpz.LaxFamily Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.Yangian Kpz.Yangian.Corrected Kpz.ThermalVertex Kpz.ThermalCurrent Kpz.ThermalCurrent.Laurent
open Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Kpz.Profile Kpz.ThermalTransport.FiniteRow
open Kpz.ThermalCurrent.Laurent.Network (avg)
open scoped Matrix.Norms.L2Operator Kronecker
namespace Kpz.ThermalCorrected
attribute [local instance 100] LieRing.ofAssociativeRing

/-- An average is no larger than its terms. -/
theorem mean_norm {α : Type} [Fintype α] [DecidableEq α] {K : ℕ} {Y : ℕ → Mat α} {C : ℝ} (hC : 0 ≤ C) (h : ∀ i < K, ‖Y i‖ ≤ C) : ‖avg K Y‖ ≤ C := by
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · simpa only [avg,range_zero,sum_empty,smul_zero,norm_zero] using hC
  have hK' : (0:ℝ) < K := Nat.cast_pos.mpr hK
  rw [avg,norm_smul,norm_inv,Complex.norm_natCast,inv_mul_le_iff₀ hK']
  refine (norm_sum_le _ _).trans ((sum_le_sum fun i hi => h i (mem_range.mp hi)).trans ?_)
  rw [sum_const,card_range,nsmul_eq_mul]

/-- The averages do not increase the norm. -/
theorem raw_norm {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] (V : Network HalfSpin.rows) (X : Mat (Cfg 2 1)) {L : List (List (Slot HalfSpin.rows α))} (h : Separated L.flatten) :
    ‖V.raw X L‖ ≤ ‖X‖ := by
  induction L with
  | nil => exact norm_siteHom α X
  | cons B L ih =>
    have h' : Separated (B++L.flatten) := h
    obtain ⟨hB,hL,hBL⟩ := List.pairwise_append.mp h'
    have hn := ih hL
    change ‖avg B.length (V.descTerm L.flatten B (V.raw X L))‖ ≤ _
    refine mean_norm (norm_nonneg X) fun n hn' => ?_
    have hu : IsUnitary (V.descFactor 1 L.flatten (B.drop (B.length-n))) := by
      refine IsUnitary.prod _ _ fun x hx => ?_
      exact (V.sweep_unit 1 x).mul (IsUnitary.map (V.outgoing_unit fun y hy => hBL x (List.mem_of_mem_drop hx) y hy) (auxStar _ _))
    rw [Network.descTerm,turnBy_norm_eq (by rw [conjTranspose_conjTranspose]; exact hu.right)]
    exact hn

theorem amplitude_norm {Ω ι : Type} [Fintype Ω] [DecidableEq Ω] [Nonempty Ω] (R : Registers Ω ι) (V : Network HalfSpin.rows) (X : Mat (Cfg 2 1)) {L : List (List ι)} (h : L.flatten.Nodup)
    (i l : Fin 2) : ‖R.amplitude V X L i l‖ ≤ ‖X‖ := by
  refine (blocks_norm (V.raw X (L.map (List.map R.slot))) (fun _ => l) (fun _ => i)).trans (raw_norm V X ?_)
  rw [← List.map_flatten]
  exact R.slot_separated h

theorem amplitude_size {Ω ι : Type} [Fintype Ω] [DecidableEq Ω] [Nonempty Ω] (R : Registers Ω ι) (V : Network HalfSpin.rows) (X : Mat (Cfg 2 1)) (L : List (List ι))
    (i l : Fin 2) : normalizedHS (R.amplitude V X L i l) ≤ 2*normalizedHS (V.raw X (L.map (List.map R.slot))) := by
  refine (blocks_hs (V.raw X (L.map (List.map R.slot))) (fun _ => l) (fun _ => i)).trans (mul_le_mul_of_nonneg_right ?_ (normalizedHS_nonneg _))
  rw [Real.sqrt_le_left zero_le_two]
  have : Fintype.card (Cfg 2 1) = 2 := by simp [Cfg]
  rw [this]
  norm_num

end Kpz.ThermalCorrected
