import Kpz.YangianBoundary.Placement
import Kpz.YangianBoundary.Reorder
import Kpz.YangianBoundary.Range

/-!
# A finite-range Hamiltonian for a row with a bounded gap

A difference of two prefix logarithms is supported on a bounded
window ending at the latest site. The exact cancellation of earlier
letters applies separately to each order in the flow.
-/

noncomputable section

open Matrix Finset Filter Topology Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open Kpz.ThermalState Kpz.ThermalHierarchy
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.Yangian.BoundaryRow

open Periodic

variable {N d L : ℕ} [NeZero d] {G : LieAlg N} {V : Rep G (Fin d)}
    (Q : RationalSquare V) (v : Fin N → ℝ) (μ : ℝ)

omit [NeZero d] in
lemma interaction_nil {p : Fin L} (x : Flows) :
    interaction Q ([] : Word p) x = 0 := by
  have e : logarithm Q ([] : Word p) = fun _ => 0 := by
    funext u
    rw [logarithm, show row Q ([] : Word p) = fun _ => 1 from rfl, deriv_const, zero_mul]
  simp [interaction_sum,order,e]

namespace Plan

variable [NeZero L] {S T : Plan} {x : Flows} {u : ℝ} {q : ℕ}

def depth (q : ℕ) (x : Flows) := 2+width x*q

def gain (S : Plan) (x : Flows) (a : ℕ) (i : Fin L) :=
  interaction Q (segment L S a (i.val+1)) x - interaction Q (segment L S a i.val) x

def density (S : Plan) (x : Flows) (q : ℕ) (i : Fin L) :=
  (-μ) • loc i (V.act v) + gain Q S x (i.val-depth q x) i

def ceiling (u : ℝ) (x : Flows) (q : ℕ) :=
  |μ| * ‖V.act v‖ + 2 * cost Q u x (depth q x+1)

omit [NeZero d] in
lemma gain_none {i : Fin L} (hi : S i.val = none) {a : ℕ} (ha : a ≤ i.val) :
    gain Q S x a i = 0 := by
  rw [gain,← segment_split L S ha (Nat.le_succ _), segment_none L hi,List.append_nil,sub_self]

lemma occupied (h : Spacing S q) {i : Fin L} (hi : S i.val ≠ none) (hx : depth q x ≤ i.val) :
    width x ≤ ordinary (segment L S (i.val-depth q x) i.val) := by
  have ha := many h hi i.isLt.le le_rfl hx
  rw [← segment_split L S (show i.val-depth q x ≤ i.val-width x*q by unfold depth; omega)
      (Nat.sub_le ..),ordinary_append]
  omega

lemma gain_eq (h : Spacing S q) (x : Flows) (i : Fin L) :
    gain Q S x (i.val-depth q x) i = gain Q S x 0 i := by
  by_cases hx : depth q x ≤ i.val
  · by_cases hi : S i.val = none
    · rw [gain_none Q hi (Nat.sub_le ..),gain_none Q hi (Nat.zero_le _)]
    have e := cut Q (k := segment L S 0 (i.val-depth q x))
      (r := segment L S i.val (i.val+1)) (by
        rw [segment_split L S (Nat.zero_le _) (Nat.sub_le ..),
          segment_split L S (Nat.zero_le _) (Nat.le_succ _)]
        exact distinct ..) (occupied h hi hx)
    rw [segment_split L S (Nat.zero_le _) (Nat.sub_le ..),
      segment_split L S (Nat.zero_le _) (Nat.le_succ _),
      segment_split L S (Nat.sub_le ..) (Nat.le_succ _)] at e
    exact e.symm
  · rw [Nat.sub_eq_zero_of_le (by omega : i.val ≤ depth q x)]

lemma gain_early (S : Plan) (x : Flows) (q : ℕ) (i : Fin L) :
    Before (i.val+1) (gain Q S x (i.val-depth q x) i) := by
  intro j hj a b
  have hj' : j ≠ 0 := by intro e; subst j; simp at hj
  rw [siteMU_E]
  exact ((outside Q hj' (fun hm => by have := node hm; omega) x _).sub_left
    (outside Q hj' (fun hm => by have := node hm; omega) x _)).eq

lemma gain_late (h : Spacing S q) (x : Flows) (i : Fin L) :
    After (i.val-depth q x) (gain Q S x (i.val-depth q x) i) := by
  by_cases hi : S i.val = none
  · rw [gain_none Q hi (Nat.sub_le ..)]
    exact Avoid.zero
  intro j hj a b
  rw [siteMU_E]
  by_cases hj' : j = 0
  · subst j
    have e := probe_free Q (r := segment L S i.val (i.val+1))
      (by rw [segment_split L S (Nat.sub_le ..) (Nat.le_succ _)]; exact distinct ..)
      (occupied h hi (by omega : depth q x ≤ i.val)) (eu a b)
    rw [segment_split L S (Nat.sub_le ..) (Nat.le_succ _)] at e
    exact e.eq
  exact ((outside Q hj' (fun hm => by have := node hm; omega) x _).sub_left
    (outside Q hj' (fun hm => by have := node hm; omega) x _)).eq

lemma ceiling_nonneg (u : ℝ) (x : Flows) (q : ℕ) : 0 ≤ ceiling Q v μ u x q := by
  have h := (norm_nonneg _).trans (interaction_norm Q u (l := ([] : Word (0 : Fin 1)))
    (by simp [Binary]) (Nat.zero_le (depth q x+1)) x)
  unfold ceiling
  positivity

lemma finite (h : Spacing S q) (hu : TwoValues S u) (x : Flows) :
    FiniteRange (density Q v μ S x q (L := L)) (depth q x+1) (ceiling Q v μ u x q) where
  positive := by omega
  nonneg := ceiling_nonneg ..
  herm i := by
    rw [density,gain,conjTranspose_add,conjTranspose_sub,conjTranspose_smul,
      star_trivial,conjTranspose_loc,V.act_herm v,interaction_star,interaction_star]
  norm i := by
    unfold density ceiling gain
    rw [two_mul]
    refine (norm_add_le ..).trans (add_le_add ?_ ((norm_sub_le ..).trans (add_le_add
      (interaction_norm Q u (binary hu L _ _) ((segment_length ..).trans (by omega)) _)
      (interaction_norm Q u (binary hu L _ _) ((segment_length ..).trans (by omega)) _))))
    rw [norm_smul,Real.norm_eq_abs,abs_neg]
    exact mul_le_mul_of_nonneg_left (Kpz.Experiment.norm_loc_op_le _ _) (abs_nonneg _)
  before i := by
    refine Avoid.add (Avoid.real ?_ _) (gain_early Q S x q i)
    intro j hj a b
    exact loc_comm (show i ≠ j by intro e; subst j; omega) _ _
  after i := by
    rw [Nat.add_sub_add_right]
    refine Avoid.add (Avoid.real ?_ _) (gain_late Q h x i)
    intro j hj a b
    exact loc_comm (show i ≠ j by intro e; subst j; omega) _ _

lemma total (h : Spacing S q) (x : Flows) :
    ∑ i : Fin L, density Q v μ S x q i = field v μ V L + interaction Q (word L S) x := by
  let f := fun i => interaction Q (segment L S 0 i) x
  simp only [density,Finset.sum_add_distrib,← Finset.smul_sum, gain_eq Q h]
  rw [show (∑ i : Fin L, gain Q S x 0 i) = ∑ j ∈ Finset.range L, (f (j+1)-f j)
    from Fin.sum_univ_eq_sum_range (fun j => f (j+1)-f j) L, Finset.sum_range_sub]
  unfold f
  rw [segment_empty,interaction_nil,sub_zero]
  rfl

end Plan
end Kpz.Yangian.BoundaryRow
