import Kpz.ThermalPressure.LazyCellReal
import Kpz.ThermalPressure.LazyCellCharge
import Kpz.ThermalPressure.LazyKeep

/-!
# Weak localization on cells of fundamental spins
-/

noncomputable section

open Matrix Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary
open Kpz.ThermalState Kpz.Rows.Finite Filter Metric
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder Topology

namespace Kpz.ThermalPressure

open scoped InnerProductSpace

namespace HalfLine
variable {d n : ℕ} [NeZero d] {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]

variable {η : Bond d} {β : ℝ} {G : GibbsLimit η β} {R : Gate α d} {T : Train η R}

open Kpz.Profile Kpz.Profile.Scatter Kpz.Profile.Scatter.RectangleModule
open Kpz.Yangian.Cells Kpz.Profile.Casimir Finset

variable {S : Kpz.LaxFamily.Setting n d} {a s m : ℕ} {q : One d}


open Kpz.ThermalState.Fusion OddCell

variable [NeZero m] {ξ : Bond (d^m)} {g : GibbsLimit ξ β}
  {u t K B C : ℝ} {i : RowIndex d}

lemma paired_initial (P : RectangleModule α d (i.1.val+1) (i.2+1))
    (ht : trace q = 0) (u : ℝ) (hc : Scatter.spinFactor d * ‖q‖ ≤ C) :
    normalizedHS (P.pairCharge q) ≤ C*(width i+|u|) := by
  refine (normalizedHS_op_le _).trans
    ((P.pairCharge_bound (row_lt i) (Nat.succ_pos _) ht).trans ?_)
  rw [mul_right_comm,show ((i.2+1:ℕ):ℝ) = width i by simp [Kpz.ThermalState.Fusion.width]]
  exact mul_le_mul hc (le_add_of_nonneg_right (abs_nonneg u)) (width_pos i).le
    ((by unfold Scatter.spinFactor; positivity : 0 ≤ Scatter.spinFactor d * ‖q‖).trans hc)

lemma real_rotates (P : RectangleModule α d a s) (hS : IsDefiningSU S)
    (ha : a ≤ d) (ha₀ : 1 ≤ a) (u : ℝ) (j : Fin n) :
    Commute (P.realGate S hS ha ha₀ u).R (auxHom α (Fin d) ((P.aux S hS ha).T j) +
      siteHom α (Fin d) (S.V.T j)) := by
  simpa only [S.V.act_single_smul,Complex.ofReal_one,one_smul,aux_T] using
    (P.realGate_charge S hS ha ha₀ u (Pi.single j 1)).comm

lemma real_cut (P : RectangleModule α d (i.1.val+1) (i.2+1)) (hS : IsDefiningSU S)
    (hc : ∀ j, ξ.Conserves (cellSpin (S.V.T j) m)) (ht : trace q = 0)
    (hp : 0 < g.susceptibility (cellSpin q m))
    (hC : Scatter.spinFactor d * ‖q‖ ≤ C) (hd : 1+(d:ℝ) ≤ C)
    (T : Train ξ (cellGate (P.realGate S hS (row_lt i).le (Nat.succ_pos _) u) m))
    (hT : T.FixedEnds) (hB : T.B ≤ B)
    (hf : Fresh ξ β (cellGate (P.realGate S hS (row_lt i).le (Nat.succ_pos _) u) m))
    (x : g.PhysicalCut (cellSpin q m))
    (hx : Realizes (cellGate (P.realGate S hS (row_lt i).le (Nat.succ_pos _) u) m)
      (P.action q) x) : WeakCut g x.transported (width i+|u|) (price ξ β B*C) := by
  have hg := real_cell_gap P hS (Nat.succ_pos _) (row_lt i).le (Nat.succ_pos _) u m
  apply hg.weakCut hT (ConservedRotations.cell hc (real_rotates P hS _ _ u))
    (action_span P hS _ ht) (fun w _ => (x.at_cut T hf hp hx).limit_left w)
    (left_transported hp hx) hB
  · exact le_add_of_le_of_nonneg (width_ge_one (Nat.succ_pos _) (Nat.succ_pos _)) (abs_nonneg _)
  · exact (width_radius i u).trans (mul_le_mul_of_nonneg_right hd
      (add_nonneg (width_pos i).le (abs_nonneg u)))
  exact (action_pair_le P (row_lt i).le ht).trans (paired_initial P ht u hC)

omit [NeZero m] in
lemma paired_cut (P : RectangleModule α d (i.1.val+1) (i.2+1)) (hS : IsDefiningSU S)
    (hc : ∀ j, ξ.Conserves (cellSpin (S.V.T j) m)) (hq : trace q = 0)
    (ht : |t| ≤ 1) (hK : 1 ≤ K)
    (hg : AdjointGap (cellGate (P.pairedAsGate (Nat.succ_pos _) (row_lt i)
      (Nat.succ_pos _) u t ht) m) (spins P.chargeTensor) (K*(width i+|u|)))
    (hC : Scatter.spinFactor d * ‖q‖ ≤ C) (hd : K ≤ C)
    (T : Train ξ (cellGate (P.pairedAsGate (Nat.succ_pos _) (row_lt i)
      (Nat.succ_pos _) u t ht) m))
    (hT : T.FixedEnds) (hB : T.B ≤ B)
    (x : g.form.H)
    (hx : ∀ w ∈ leftLocal (d^m), Tested T g (Train.register (d^m) (P.pairCharge q)) x w)
    (hl : x ∈ leftSpace g) : WeakCut g x (width i+|u|) (price ξ β B*C) := by
  have he := paired_span P hS (row_lt i)
  have hz := hg.change he
  have hQ := pair_mem P hq
  rw [he] at hQ
  have hp : 1 ≤ width i+|u| := le_add_of_le_of_nonneg (width_one i) (abs_nonneg u)
  exact hz.weakCut hT (ConservedRotations.cell hc (fun j => P.pairCharge_commute _ u t))
    hQ hx hl hB (one_le_mul_of_one_le_of_one_le hK hp)
    (mul_le_mul_of_nonneg_right hd (zero_le_one.trans hp)) (paired_initial P hq u hC)

variable {ι : RowIndex d → Type} [∀ i, Fintype (ι i)] [∀ i, DecidableEq (ι i)]
  [∀ i, Nonempty (ι i)]

theorem cell_cuts (hS : IsDefiningSU S) (hc : ∀ j, ξ.Conserves (cellSpin (S.V.T j) m))
    (hq : trace q = 0) (g : GibbsLimit ξ β) (hp : 0 < g.susceptibility (cellSpin q m))
    (ho : Odd m) (P : ∀ i : RowIndex d, RectangleModule (ι i) d (i.1.val+1) (i.2+1))
    (B : ℝ) :
    ∃ C : ℝ, 1 ≤ C ∧
      (∀ i (u : ℝ), ∀ T : Train ξ (cellGate
        ((P i).realGate S hS (row_lt i).le (Nat.succ_pos _) u) m),
        T.FixedEnds → T.B ≤ B → Fresh ξ β (cellGate
          ((P i).realGate S hS (row_lt i).le (Nat.succ_pos _) u) m) →
        ∀ x : g.PhysicalCut (cellSpin q m),
          Realizes (cellGate ((P i).realGate S hS (row_lt i).le (Nat.succ_pos _) u) m)
            ((P i).action q) x → WeakCut g x.transported (width i+|u|) C) ∧
      (∀ i (u t : ℝ) (ht : |t| ≤ 1), ∀ T : Train ξ (cellGate
        ((P i).pairedAsGate (Nat.succ_pos _) (row_lt i) (Nat.succ_pos _) u t ht) m),
        T.FixedEnds → T.B ≤ B → ∀ x : g.form.H,
          (∀ w ∈ leftLocal (d^m), Tested T g (Train.register (d^m) ((P i).pairCharge q)) x w) →
          x ∈ leftSpace g → WeakCut g x (width i+|u|) C) := by
  obtain ⟨K,hK,hg⟩ := paired_gap P m ho
  let D := max (max (1+d:ℝ) K) (Scatter.spinFactor d * ‖q‖)
  have hd : 1+(d:ℝ) ≤ D := (le_max_left _ _).trans (le_max_left _ _)
  have hk : K ≤ D := (le_max_right _ _).trans (le_max_left _ _)
  have hb : Scatter.spinFactor d * ‖q‖ ≤ D := le_max_right _ _
  exact ⟨price ξ β B * D,one_le_mul_of_one_le_of_one_le (price_large _ _ _).1 (hK.trans hk),
    fun i _ T => real_cut (P i) hS hc hq hp hb hd T,
    fun i u t ht T => paired_cut (P i) hS hc hq ht hK (hg i u t ht) hb hk T⟩


end HalfLine

end Kpz.ThermalPressure
