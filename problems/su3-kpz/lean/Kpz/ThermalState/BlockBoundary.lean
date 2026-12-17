import Kpz.ThermalState.BlockFinite

/-!
# Choosing a finite initial state before the independent blocks

The first interval may have any prescribed positive density. A free
Gibbs state on the remaining sites then has a half-line limit. Testing
against arbitrary finite matrices gives a contractive positive
functional, with no cost depending on their support length.
-/

noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Interval
namespace Kpz.ThermalState.Block
open Kpz.Lax Kpz.LaxFamily Kpz.Setting Kpz.Yangian Finset
open Kpz.CurrentBound
variable {d n : ℕ} [NeZero d]

open Kpz.Rows Kpz.Experiment

variable (η : Bond d) (β : ℝ) (P : Segment d) (l : ℕ)

/-- Product of a specified interval and an independent Gibbs half-line.
The observable begins l sites inside the specified interval. -/
def startWord (x : Word d) :=
  ntr (P.mat * word x l P.len) * continuation η β (skip x (P.len-l))

/-- Conditional functional on a finite matrix at this offset. -/
def start (A : Obs d n) : ℂ :=
  ∑ v, cf v A * startWord η β P l (basisWord v)

/-- The same functional with a finite free remainder of m sites. -/
def startFinite (A : Obs d n) (m : ℕ) :=
  ntr (tensor P.mat (freeState η β m) * padL d 0 (P.len+m) l n A)

variable {l} {x : Word d}

theorem start_word_limit (hl : l ≤ P.len) (hx : Stops x n) :
    Tendsto (startFinite η β P l (word x 0 n)) atTop (𝓝 (startWord η β P l x)) := by
  refine ((continuation_tendsto η β (hx.skip (P.len-l))).const_mul
    (ntr (P.mat * word x l P.len))).congr' ?_
  filter_upwards [eventually_ge_atTop n] with m hm
  rw [startFinite, word_pad hx (by omega), tensor_word,
    Nat.sub_eq_zero_of_le hl, freeState_eval]

theorem start_limit (hl : l ≤ P.len) (A : Obs d n) :
    Tendsto (startFinite η β P l A) atTop (𝓝 (start η β P l A)) := by
  have h := tendsto_finsetSum univ fun v _ =>
    (start_word_limit η β P hl (basisWord_stops v)).const_mul (cf v A)
  refine h.congr' (Eventually.of_forall fun m => ?_)
  conv_rhs => rw [← decompose_words A]
  simp only [startFinite, map_sum, map_smul, Finset.mul_sum, Matrix.mul_smul, ntr_sum, ntr_smul]

theorem start_word (hl : l ≤ P.len) (hx : Stops x n) :
    start η β P l (word x 0 n) = startWord η β P l x :=
  tendsto_nhds_unique (start_limit η β P hl _) (start_word_limit η β P hl hx)

theorem start_mixture (hl : l ≤ P.len) {ι : Type*} (s : Finset ι) (z : ι → ℂ)
    (A : ι → Obs d n) :
    start η β P l (∑ i ∈ s, z i • A i) = ∑ i ∈ s, z i * start η β P l (A i) := by
  refine tendsto_nhds_unique (start_limit η β P hl _) ?_
  have h := tendsto_finsetSum s fun i _ => (start_limit η β P hl (A i)).const_mul (z i)
  exact h.congr' (Eventually.of_forall fun m => by
    simp only [startFinite, map_sum, map_smul, Finset.mul_sum, Matrix.mul_smul, ntr_sum, ntr_smul])

theorem start_norm (hl : l ≤ P.len) (A : Obs d n) : ‖start η β P l A‖ ≤ ‖A‖ := by
  refine le_of_tendsto (start_limit η β P hl A).norm ?_
  filter_upwards [eventually_ge_atTop n] with m hm
  exact (state_estimate (tensor_nonnegative P.nonneg (freeState_nonnegative η β m))
    (by rw [tensor_ntr, P.normalized, freeState_normalized, mul_one]) _).trans
      (norm_padL_le (by omega) 0 A)

theorem start_nonnegative (hl : l ≤ P.len) {A : Obs d n} (ha : 0 ≤ A) :
    0 ≤ start η β P l A := by
  refine ge_of_tendsto (start_limit η β P hl A) ?_
  filter_upwards [eventually_ge_atTop n] with m hm
  exact nonneg_ntr_product (tensor_nonnegative P.nonneg (freeState_nonnegative η β m))
    (pad_nonnegative (by omega) ha)

theorem start_normalized (hl : l ≤ P.len) (n : ℕ) :
    start η β P l (1 : Obs d n) = 1 := by
  refine tendsto_nhds_unique (start_limit η β P hl _) ?_
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop n] with m hm
  rw [startFinite, pad_identity (by omega), Matrix.mul_one, tensor_ntr, P.normalized,
    freeState_normalized, mul_one]

theorem start_full (hl : l+n ≤ P.len) (A : Obs d n) :
    start η β P l A = ntr (P.mat * padL d 0 P.len l n A) := by
  have he (v : Fin n → Lt d) :
      startWord η β P l (basisWord v) = ntr (P.mat * padL d 0 P.len l n
        (word (basisWord v) 0 n)) := by
    have ht := ((basisWord_stops v).skip (P.len-l)).mono (by omega : n-(P.len-l) ≤ 0)
    rw [startWord, continuation_empty η β ht, mul_one, word_pad (basisWord_stops v) hl]
  conv_rhs => rw [← decompose_words A]
  simp only [start, he, map_sum, map_smul, Finset.mul_sum, Matrix.mul_smul, ntr_sum, ntr_smul]

end Kpz.ThermalState.Block
