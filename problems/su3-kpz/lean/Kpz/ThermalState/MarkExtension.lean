import Kpz.ThermalState.MarkProjection

/-!
# Extending a fixed initial segment by another block

After specifying any positive segment, the remaining Gibbs half-line
can be exposed one independent block at a time. This gives a direct
renewal identity on arbitrary matrices, including linear combinations
with cancellations between their tensor components.
-/

noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Interval
namespace Kpz.ThermalState.Block
open Kpz.Lax Kpz.LaxFamily Kpz.Setting Kpz.Yangian Finset
open Kpz.CurrentBound
open Kpz.Rows Kpz.Experiment
variable {N d n m : ℕ} {G : LieAlg N} {V : Rep G (Fin d)} [NeZero d] {η : Bond d} {h : Two d} {σ : ℝ}

variable (η : Bond d) (β : ℝ) (S : Scale (Z η β)) (P : Segment d) {l : ℕ}

theorem startWord_join (hl : l ≤ P.len) (Q : Segment d) (x : Word d) :
    startWord η β (P.join Q) l x =
      ntr (P.mat * word x l P.len) * startWord η β Q 0 (skip x (P.len-l)) := by
  change ntr (tensor P.mat Q.mat * word x l (P.len+Q.len)) *
    continuation η β (skip x (P.len+Q.len-l)) = _
  rw [tensor_word, Nat.sub_eq_zero_of_le hl, startWord, Nat.sub_zero, skip_skip,
    show P.len+Q.len-l = P.len-l+Q.len by omega, mul_assoc]

theorem interval_startWord (x : Word d) (i j : ℕ) :
    startWord η β (interval η β (i+j)) i x = contracted η β x (i,j) := by
  change ntr (state η β (i+j) * word x i (i+j+1)) *
    continuation η β (skip x (i+j+1-i)) = _
  rw [show i+j+1-i = j+1 by omega]
  rfl

theorem interval_start (A : Obs d n) (i j : ℕ) :
    start η β (interval η β (i+j)) i A = conditional η β A (i,j) := by
  simp only [start, interval_startWord, conditional]

theorem startWord_step (hl : l ≤ P.len) {x : Word d} (hx : Stops x n) :
    HasSum (fun j => ((law η β S).w j:ℂ) *
      startWord η β (P.join (interval η β j)) l x) (startWord η β P l x) := by
  refine ((continuation_mass η β S (hx.skip (P.len-l))).mul_left
    (ntr (P.mat * word x l P.len))).congr_fun fun j => ?_
  have he := interval_startWord η β (skip x (P.len-l)) 0 j
  rw [zero_add] at he
  rw [startWord_join η β P hl, he, mul_left_comm]

/-- A new independent block can be sampled after any prescribed
initial segment, even if the matrix crosses the new boundary. -/
theorem start_step (hl : l ≤ P.len) (A : Obs d n) :
    HasSum (fun j => ((law η β S).w j:ℂ) *
      start η β (P.join (interval η β j)) l A) (start η β P l A) := by
  refine (hasSum_sum (s := univ) (fun v _ =>
    (startWord_step η β S P hl (basisWord_stops v)).mul_left (cf v A))).congr_fun fun j => ?_
  rw [start, Finset.mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem stationary_first (A : Obs d (n+1)) :
    HasSum (fun p : ℕ × ℕ => ((law η β S).joint p:ℂ) *
      start η β (interval η β (p.1+p.2)) p.1 A) (bulkValue η β A) := by
  refine (stationary_matrix η β S A).congr_fun ?_
  rintro ⟨i,j⟩
  rw [interval_start]

end Kpz.ThermalState.Block
