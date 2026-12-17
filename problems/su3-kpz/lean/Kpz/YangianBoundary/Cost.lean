import Kpz.YangianBoundary.Cut
import Kpz.YangianEnergy.OpenCut

/-!
# Uniform costs for finite groups of gates

A bounded number of spectral factors has bounded Taylor coefficients
independently of the chain length. The bounds depend on the chosen
extra rapidity and the number of gates, as allowed by the pressure
argument.
-/

noncomputable section

open Matrix Finset Filter Topology Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open Kpz.ThermalState Kpz.ThermalHierarchy


namespace Kpz.Yangian.BoundaryRow

open Periodic

variable {N d L : ℕ} {G : LieAlg N} {V : Rep G (Fin d)} (Q : RationalSquare V)
    {p : Fin L}

section Jets

open scoped Matrix.Norms.Operator

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def jet (f : ℝ → Mat ι) (n : ℕ) := iteratedDeriv n f 0

lemma jet_mul {f g : ℝ → Mat ι} (hf : Smooth f) (hg : Smooth g) (n : ℕ) :
    jet (fun t => f t * g t) n = ∑ i ∈ range (n+1), n.choose i • jet f i * jet g (n-i) := by
  rw [jet, iteratedDeriv_fun_mul (smooth_at hf n _) (smooth_at hg n _)]
  simp only [jet,nsmul_eq_mul]

omit [DecidableEq ι] in
lemma jet_const (A : Mat ι) (n : ℕ) :
    jet (fun _ => A) n = if n = 0 then A else 0 := iteratedDeriv_const

lemma jet_gate (a : Letter p) (n : ℕ) :
    jet (gate Q a) n = pair a.fresh (jet (fun u => Q.R (u-a.shift)) n) :=
  iterated_linear ((pair a.fresh).toLinearMap.restrictScalars ℝ)
    (Q.smooth_R.comp (contDiff_id.sub contDiff_const)) n 0

lemma jet_log (l : Word p) (n : ℕ) :
    jet (logarithm Q l) n = ∑ i ∈ range (n+1),
      n.choose i • jet (row Q l) (i+1) * (jet (row Q l) (n-i))ᴴ := by
  unfold logarithm
  rw [jet_mul (smooth_deriv (smooth_row Q l)) (smooth_star (smooth_row Q l))]
  exact Finset.sum_congr rfl fun i _ => by
    rw [jet, jet, jet, jet, iteratedDeriv_succ', iterated_star (smooth_row Q l)]
    rfl

end Jets

open scoped Matrix.Norms.L2Operator

def Binary (u : ℝ) (l : Word p) := ∀ a ∈ l, a.shift = 0 ∨ a.shift = u

lemma Binary.append {u : ℝ} {l r : Word p} (hl : Binary u l) (hr : Binary u r) :
    Binary u (l++r) := by
  intro a ha
  exact (List.mem_append.mp ha).elim (hl a) (hr a)

variable (u : ℝ)

def gateCost (n : ℕ) := ‖jet Q.R n‖ + ‖jet (fun t => Q.R (t-u)) n‖

def rowCost : ℕ → ℕ → ℝ
  | 0, _ => 1
  | m+1, n => 1 + ∑ i ∈ range (n+1), n.choose i * gateCost Q u i * rowCost m (n-i)

lemma rowCost_pos (m n : ℕ) : 1 ≤ rowCost Q u m n := by
  induction m generalizing n with
  | zero => exact le_rfl
  | succ m ih =>
    rw [rowCost]
    refine le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => ?_)
    exact mul_nonneg (by unfold gateCost; positivity) (zero_le_one.trans (ih _))

lemma gate_norm (a : Letter p) (ha : a.shift = 0 ∨ a.shift = u) (n : ℕ) :
    ‖jet (gate Q a) n‖ ≤ gateCost Q u n := by
  rw [jet_gate]
  have h (M : Two d) : ‖pair a.fresh M‖ ≤ ‖M‖ := by
    let F : Two d →⋆ₐ[ℂ] ChainOp d L :=
      {pair a.fresh with map_star' := fun M => (pair_star a.fresh M).symm}
    exact NonUnitalStarAlgHom.norm_apply_le F M
  apply (h _).trans
  unfold gateCost
  rcases ha with h|h
  · simp only [h, sub_zero]
    exact le_add_of_nonneg_right (norm_nonneg _)
  · rw [h]
    exact le_add_of_nonneg_left (norm_nonneg _)

lemma row_norm [NeZero d] {l : Word p} (hl : Binary u l) {m : ℕ} (hm : l.length ≤ m) (n : ℕ) :
    ‖jet (row Q l) n‖ ≤ rowCost Q u m n := by
  induction l generalizing m n with
  | nil =>
    refine le_trans ?_ (rowCost_pos Q u m n)
    rw [funext (row_nil Q),jet_const]
    split <;> simp
  | cons a l ih =>
    obtain _|m := m
    · simp at hm
    have hh := ih (fun b hb => hl b (List.mem_cons_of_mem _ hb)) (m := m)
      (Nat.le_of_succ_le_succ hm)
    rw [funext (row_cons Q a l),jet_mul (smooth_gate Q a) (smooth_row Q l),rowCost]
    refine (norm_sum_le ..).trans ((Finset.sum_le_sum fun i _ => ?_).trans
      (le_add_of_nonneg_left zero_le_one))
    exact (norm_mul_le ..).trans (mul_le_mul
      ((norm_nsmul_le ..).trans (mul_le_mul_of_nonneg_left
        (gate_norm Q u a (hl a List.mem_cons_self) i) (by positivity)))
      (hh _) (norm_nonneg _) (by unfold gateCost; positivity))

def orderCost (m n : ℕ) := ∑ i ∈ range (n+1),
  (n.choose i:ℝ) * rowCost Q u m (i+1) * rowCost Q u m (n-i)

lemma order_norm [NeZero d] {l : Word p} (hl : Binary u l) {m : ℕ} (hm : l.length ≤ m)
    (n : ℕ) : ‖order Q l n‖ ≤ orderCost Q u m n := by
  change ‖Complex.I • jet (logarithm Q l) n‖ ≤ _
  rw [norm_smul,Complex.norm_I,one_mul,jet_log]
  refine (norm_sum_le ..).trans (Finset.sum_le_sum fun i _ => ?_)
  have hr := row_norm Q u hl hm
  refine (norm_mul_le ..).trans (mul_le_mul
    ((norm_nsmul_le ..).trans (mul_le_mul_of_nonneg_left (hr _) (by positivity)))
    ?_ (norm_nonneg _) (mul_nonneg (by positivity) (zero_le_one.trans (rowCost_pos ..))))
  change ‖star (jet (row Q l) (n-i))‖ ≤ _
  rw [norm_star]
  exact hr _

def cost (x : Flows) (m : ℕ) := ∑ n ∈ x.support, |x n| * orderCost Q u m n

theorem interaction_norm [NeZero d] {l : Word p} (hl : Binary u l) {m : ℕ}
    (hm : l.length ≤ m) (x : Flows) :
    ‖interaction Q l x‖ ≤ cost Q u x m := by
  rw [interaction_sum]
  refine (norm_sum_le ..).trans (Finset.sum_le_sum fun n _ => ?_)
  rw [norm_smul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (order_norm Q u hl hm n) (abs_nonneg _)

end Kpz.Yangian.BoundaryRow
