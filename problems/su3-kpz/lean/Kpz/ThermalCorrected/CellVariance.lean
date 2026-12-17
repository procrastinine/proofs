import Kpz.ThermalCorrected.CentralVariance
import Kpz.ThermalCorrected.GroupedMean

/-!
# The susceptibility of a grouped cell

The factor four is the normalization of the loss of the spin in
the transmitted register. The average of this quantity is twice
the coefficient used in the scalar renewal estimate.
-/

noncomputable section

open Matrix MeasureTheory Filter Finset Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Setting
open Kpz.Singlet Kpz.Rows Kpz.Yangian Kpz.ThermalState Kpz.ThermalTransport.Auxiliary
open scoped Topology InnerProductSpace ComplexConjugate Matrix.Norms.L2Operator

namespace Kpz.ThermalTransport.FiniteRow

variable {d n N r : ℕ} [NeZero d] {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]
    {η : Bond d} {B β t v C ρ : ℝ}

open Kpz.ThermalState.Block Kpz.Experiment Kpz.Yangian.Corrected
open scoped MatrixOrder ComplexOrder
variable {q : One d} {S : Cartesian (One d)}

namespace Renewal.Cell

variable {m : ℕ}

def segment (η : Bond d) (β : ℝ) (w : Cell m) : Segment d :=
  chain η β (blocks w)

lemma segment_size (η : Bond d) (β : ℝ) (w : Cell m) : (segment η β w).len = size w :=
  chain_length η β _

def spread (η : Bond d) (β : ℝ) (q : One d) (w : Cell m) :=
  4 * segmentVariance q (segment η β w)

theorem spread_bound (η : Bond d) (β : ℝ) (q : One d) (w : Cell m) :
    |spread η β q w| ≤ 4*‖q‖^2*(size w:ℝ)^2 := by
  rw [spread,abs_mul,abs_of_pos (show (0:ℝ) < 4 by norm_num),mul_assoc,← segment_size η β]
  exact mul_le_mul_of_nonneg_left (segmentVariance_bound q _) (by norm_num)

theorem spread_second (L : Law) (η : Bond d) (β : ℝ) (q : One d) (m : ℕ) :
    Summable (fun w : Cell m => prob L w * (spread η β q w)^2) := by
  refine ((moment L m 4).mul_right ((4*‖q‖^2)^2)).of_nonneg_of_le
    (fun w => mul_nonneg (positive L w).le (sq_nonneg _)) ?_
  intro w
  rw [← sq_abs]
  exact (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (abs_nonneg _) (spread_bound η β q w) 2)
    (positive L w).le).trans_eq (by ring)

def theta (L : Law) (m : ℕ) (χ : ℝ) := 2*χ/intensity L m

lemma theta_pos (L : Law) (m : ℕ) {χ : ℝ} (hχ : 0 < χ) : 0 < theta L m χ :=
  div_pos (by positivity) (intensity_pos L m)

theorem mean_variance (hb : BlockCentered η β q) (h₀ : ZeroSpin η β q) (hq : qᴴ = q)
    (T : Scale (Z η β)) (m : ℕ) :
    HasSum (fun w : Cell m => prob (law η β T) w * segmentVariance q (segment η β w))
      (susceptibility η q β / intensity (law η β T) m) := by
  let L := law η β T
  have he : susceptibility η q β / intensity L m =
      (L.c⁻¹ * susceptibility η q β)/L.survival m := by
    unfold intensity
    ring
  rw [he]
  refine cumulative L (hb.mean hq h₀ T) ?_ ?_ ?_
  · refine ((moment L m 2).mul_right (‖q‖^2)).of_norm_bounded fun w => ?_
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos (positive L w)]
    refine (mul_le_mul_of_nonneg_left (segmentVariance_bound q _) (positive L w).le).trans_eq ?_
    rw [segment_size]; ring
  · intro j
    simp only [segment,blocks,List.map_nil,List.nil_append,chain,Segment.join_empty]
    rfl
  · intro i w
    change segmentVariance q ((interval η β i.val).join (segment η β w)) = _
    exact segmentVariance_add (q:=q) (interval η β i.val) (segment η β w) (hb i.val)

theorem mean_loss (h : Isotropic η S) (a : Fin 3) (β : ℝ)
    (T : Scale (Z η β)) (m : ℕ) :
    HasSum (fun w : Cell m => prob (law η β T) w * spread η β (S a) w)
      (2*theta (law η β T) m (susceptibility η (S a) β)) := by
  have ht := (mean_variance (h.block_zero β a) (h.basis_zero a β) (h.herm a) T m).mul_left 4
  rw [theta,show 2*(2*susceptibility η (S a) β/intensity (law η β T) m) =
    4*(susceptibility η (S a) β / intensity (law η β T) m) by ring]
  exact ht.congr_fun fun w => by rw [spread,mul_left_comm]

end Renewal.Cell

end Kpz.ThermalTransport.FiniteRow

