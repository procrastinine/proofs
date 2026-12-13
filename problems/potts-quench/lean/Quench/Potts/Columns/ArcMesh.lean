module

public import Quench.Potts.Columns.ArcTurn

/-!
# Two free time windows on either side of a probe
-/

@[expose] public section
noncomputable section

open Finset Filter Topology
namespace Quench.Potts.Spatial.Arcs

open Heat Matrix
open scoped Classical

variable {C : Type*} [Fintype C] [DecidableEq C] {n m p l k : ℕ} {a b c β : ℝ}
local notation "X" => (Fin n → C)

abbrev times (m : ℕ) := m + (m + m)

/-- The spacing may be different on each arc. -/
def weights (m : ℕ) (a b c : ℝ) : Fin (times m) → ℝ :=
  Fin.append (fun _ : Fin m => a/m)
    (Fin.append (fun _ : Fin m => b/m) (fun _ : Fin m => c/m))

theorem weights_nonneg (m : ℕ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    ∀ i, 0 ≤ weights m a b c i := by
  intro i
  unfold weights
  induction i using Fin.addCases
  · rw [Fin.append_left];positivity
  rename_i j
  rw [Fin.append_right]
  induction j using Fin.addCases
  · rw [Fin.append_left];positivity
  rw [Fin.append_right];positivity

variable [NeZero m]

theorem weights_sum (m : ℕ) [NeZero m] (s : ℝ) :
    ∑ i, |weights m 0 s 0 i| = |s| := by
  rw [weights,Fin.sum_univ_add]
  simp only [Fin.append_left,Fin.append_right,zero_div,abs_zero,sum_const_zero,zero_add]
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left,Fin.append_right,abs_zero,sum_const_zero,add_zero,
    sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,abs_div,Nat.abs_cast]
  have := NeZero.pos m
  rw [mul_div_cancel₀ _ (by positivity)]

def bridge (m : ℕ) (a b c : ℝ) :=
  column (C := C) (weights m a b c)

def readings (m : ℕ) [NeZero m] (s : ℝ) (u g : Fin n → C → ℝ) :=
  fun j => mark (weights m 0 s 0) (u j) (g j)

def traceBlock (a b c s : ℝ) (u g : Fin n → C → ℝ) :=
  trace (probe u * (segment a 0 g * (segment b s g * segment c 0 g)))

theorem step_div (t s : ℝ) (g : Fin n → C → ℝ) (m : ℕ) :
    step (t/m) (s/m) g 1 = step t s g (1/m) := by
  simp [step,div_eq_mul_inv,mul_comm]

theorem trace_turn [NeZero n] (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (s : ℝ) (u g : Fin n → C → ℝ) :
    trace (fieldWord (bridge m a b c) (readings m s u g)) =
      trace (probe u * (step a 0 g (1/m)^m *
        (step b s g (1/m)^m * step c 0 g (1/m)^m))) := by
  unfold bridge readings
  rw [← turn (weights_nonneg _ ha hb hc)]
  simp only [weights,ringProduct_add,Fin.append_left,Fin.append_right,
    ringProduct_const,step_div]

variable [Nonempty C]

omit [NeZero m] in
theorem block_limit [NeZero n] (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (s : ℝ) (u g : Fin n → C → ℝ) :
    Tendsto (fun k : ℕ =>
      trace (fieldWord (bridge (k+1) a b c) (readings (k+1) s u g))) atTop
      (𝓝 (traceBlock a b c s u g)) := by
  simp only [trace_turn ha hb hc,traceBlock]
  exact (Heat.trace_limit (tendsto_const_nhds.mul ((segment_limit a 0 g).mul
    ((segment_limit b s g).mul (segment_limit c 0 g))))).comp (tendsto_add_atTop_nat 1)

omit [NeZero m] in
theorem bridge_limit (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hn : 0 < n) :
    Tendsto (fun k : ℕ => trace (bridge (C := C) (k+1) a b c ^ n)) atTop
      (𝓝 (ring C 2 (a+(b+c)) n)) := by
  let : NeZero n := ⟨hn.ne'⟩
  have h := block_limit ha hb hc 0 (fun (_ : Fin n) (_ : C) => 1) (fun _ _ => 0)
  unfold readings at h
  simpa only [mark_one,word_bare,traceBlock,probe_one,one_mul,segment_bare,
    bare_eq,heat_add,ring] using h

end Quench.Potts.Spatial.Arcs
end
