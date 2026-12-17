import Kpz.ThermalCorrected.IsotropicWave
import Kpz.ThermalState.MarkVariance

/-!
# Spin variance in a product of renewal blocks

In a spin-symmetric state each component has mean zero, including
when the physical representation is reducible. Consequently its
variance adds across the independent blocks of any cell.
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

theorem block_zero_of_bracket {p v : One d} (hc : η.Conserves p)
    (hv : adM p v = Complex.I • q) (β : ℝ) : BlockCentered η β q := by
  intro j
  rw [sumSpin,Finset.mul_sum,ntr_sum]
  refine sum_eq_zero fun i _ => ?_
  have he := state_invariant η β hc j
  let P := state η β j
  let Q := ∑ k : Fin (j+1), loc k p
  have hh : ntr (P * adM Q (loc i v)) = 0 := by
    rw [ad_apply,Matrix.mul_sub,ntr_sub,← Matrix.mul_assoc,he.eq,
      Matrix.mul_assoc,ntr_mul_comm Q,Matrix.mul_assoc,sub_self]
  unfold Q at hh
  rw [total_ad,hv,loc_smul,Matrix.mul_smul,ntr_smul] at hh
  exact (mul_eq_zero.mp hh).resolve_left Complex.I_ne_zero

theorem Isotropic.block_zero (h : Isotropic η S) (β : ℝ) (a : Fin 3) :
    BlockCentered η β (S a) := by
  fin_cases a
  · exact block_zero_of_bracket (h.conserves 1) h.vector.yz β
  · exact block_zero_of_bracket (h.conserves 2) h.vector.zx β
  · exact block_zero_of_bracket (h.conserves 0) h.vector.xy β

def segmentVariance (q : One d) (P : Segment d) : ℝ :=
  (ntr (P.mat * (sumSpin q P.len * sumSpin q P.len))).re

theorem segmentVariance_add (P Q : Segment d) (hp : ntr (P.mat * sumSpin q P.len) = 0) :
    segmentVariance q (P.join Q) = segmentVariance q P + segmentVariance q Q := by
  change (ntr (tensor P.mat Q.mat *
    (sumSpin q (P.len+Q.len) * sumSpin q (P.len+Q.len)))).re = _
  rw [split_spin,Matrix.add_mul,Matrix.mul_add (front _ _ _),Matrix.mul_add (back _ _ _),
    ← front_mul,← back_mul,(commute_parts _ _).symm.eq,
    Matrix.mul_add,Matrix.mul_add,Matrix.mul_add,ntr_add,ntr_add,ntr_add,
    tensor_front _ _ _ Q.normalized,tensor_back _ _ _ P.normalized,
    tensor_front_back,hp,zero_mul,add_zero,zero_add,Complex.add_re]
  rfl

theorem segmentVariance_bound (q : One d) (P : Segment d) :
    |segmentVariance q P| ≤ ‖q‖^2 * (P.len:ℝ)^2 := by
  refine (Complex.abs_re_le_norm _).trans ((state_estimate P.nonneg P.normalized _).trans
    ((norm_mul_le _ _).trans ((mul_le_mul (spin_norm _ _) (spin_norm _ _)
      (norm_nonneg _) (by positivity)).trans_eq ?_)))
  ring

theorem segmentVariance_real (hq : qᴴ = q) (P : Segment d) :
    (segmentVariance q P:ℂ) = ntr (P.mat * (sumSpin q P.len * sumSpin q P.len)) := by
  have he : (sumSpin q P.len)ᴴ = sumSpin q P.len := by
    simp only [sumSpin,conjTranspose_sum,conjTranspose_loc,hq]
  have hp : 0 ≤ sumSpin q P.len * sumSpin q P.len := by
    simpa only [star_eq_conjTranspose,he] using star_mul_self_nonneg (sumSpin q P.len)
  exact Complex.ext rfl (Complex.nonneg_iff.mp (nonneg_ntr_product P.nonneg hp)).2

end Kpz.ThermalTransport.FiniteRow

