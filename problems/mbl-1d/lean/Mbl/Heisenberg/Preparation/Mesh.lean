module

public import Mbl.Heisenberg.Preparation.Chart

/-!
# Variation of a core matrix within one mesh cell
-/

@[expose] public section
noncomputable section

namespace Mbl.Heisenberg

open Finset Mbl.Memory Mbl.Intervals Mbl.Probability.Front MeasureTheory
open scoped Matrix.Norms.L2Operator

namespace Rotation

open Spectral Metric Filter
open scoped Topology

namespace CoreProblem

open Matrix hiding zpow_neg zpow_mul

variable {u : ℝ} {r : ℕ} {I M J : Finset ℤ} {v x y z : Sample} {m : Mesh u r}
    (P : CoreProblem u I M J) (h : Size u r J)

def spread (S : Finset ℤ) (x y : Sample) := ∑ i ∈ S, |x i-y i|

lemma spread_nonneg (S : Finset ℤ) (x y : Sample) : 0 ≤ spread S x y :=
  sum_nonneg fun _ _ => abs_nonneg _

lemma spread_mono {S T : Finset ℤ} (hs : S ⊆ T) (x y : Sample) :
    spread S x y ≤ spread T x y :=
  sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => abs_nonneg _)

lemma single_le_spread {S : Finset ℤ} {i : ℤ} (hi : i ∈ S) (x y : Sample) :
    |x i-y i| ≤ spread S x y :=
  single_le_sum (f := fun i => |x i-y i|) (fun _ _ => abs_nonneg _) hi

lemma spread_add (hd : Disjoint I M) (x y : Sample) :
    spread (I ∪ M) x y = spread I x y + spread M x y := sum_union hd

def width (u : ℝ) (r : ℕ) := u^(-(100*(corePower r:ℤ)))

def Nearby (u : ℝ) (r : ℕ) (S : Finset ℤ) (x y : Sample) :=
  ∀ z ∈ S, |x z-y z| ≤ width u r

lemma nearby (hx : x ∈ P.active) (hy : y ∈ P.active) (hm : m.same J x y) :
    Nearby u r J x y :=
  fun z hz => mesh_le m (P.fields x hx z hz) (P.fields y hy z hz) (hm z hz)

lemma Nearby.symm {S : Finset ℤ} (h : Nearby u r S x y) : Nearby u r S y x :=
  fun z hz => (abs_sub_comm _ _).le.trans (h z hz)

include h

lemma width_pos : 0 < width u r := h.zpos _

lemma width_le : width u r ≤ increment u r := h.zle (by omega)

lemma spread_le {S : Finset ℤ} {a : ℝ} (hs : S ⊆ J) (ha : 0 ≤ a)
    (hh : ∀ z ∈ S, |x z-y z| ≤ a) : spread S x y ≤ u*a := by
  refine (sum_le_card_nsmul _ (fun z => |x z-y z|) a hh).trans ?_
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (h.card_le hs) ha

lemma spread_small {S : Finset ℤ} (hs : S ⊆ J) (hd : Nearby u r S x y) :
    spread S x y ≤ u^(-200:ℤ) :=
  (spread_le h hs (width_pos h).le hd).trans (h.raise le_rfl (by
    have := degree_large r; omega))

lemma matrix_spread (hx : x ∈ P.active) (hy : y ∈ P.domain)
    (hd : Nearby u r (I ∪ M) x y) :
    ‖P.matrix x - P.matrix y‖ ≤ spread I x y + u^(-740:ℤ) * spread (I ∪ M) x y := by
  have hv := P.V_lip h hx hy (spread_nonneg _ _ _) (spread_small h P.subset hd)
    (fun i hi => (abs_sub_comm _ _).le.trans (single_le_spread hi x y))
  rw [norm_sub_rev] at hv
  change ‖fieldOp I x + P.V x - (fieldOp I y + P.V y)‖ ≤ _
  rw [add_sub_add_comm,field_sub]
  exact (norm_add_le _ _).trans (add_le_add (field_norm I _) hv)

lemma matrix_sum (hx : x ∈ P.active) (hy : y ∈ P.domain)
    (hd : Nearby u r (I ∪ M) x y) :
    ‖P.matrix x - P.matrix y‖ ≤ 2 * spread (I ∪ M) x y := by
  refine (P.matrix_spread h hx hy hd).trans ?_
  rw [two_mul]
  exact add_le_add (spread_mono subset_union_left _ _)
    (mul_le_of_le_one_left (spread_nonneg _ _ _) (h.zunit (by decide)))

lemma matrix_max (hx : x ∈ P.active) (hy : y ∈ P.active) (hm : m.same J x y)
    {a : ℝ} (ha : 0 ≤ a) (hh : ∀ z ∈ J, |x z-y z| ≤ a) :
    ‖P.matrix x-P.matrix y‖ ≤ u^(2:ℤ)*a := by
  have hd := P.nearby hx hy hm
  refine (P.matrix_sum h hx (P.active_subset hy) (fun z hz => hd z (P.subset hz))).trans ?_
  refine (mul_le_mul_of_nonneg_left (spread_le h P.subset ha
    (fun z hz => hh z (P.subset hz))) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ ha
  simpa only [zpow_one] using h.raise (by linarith [h.big] : 2 ≤ u) (by decide : (1:ℤ)<2)

namespace Chart

variable {P} (C : P.Chart r v)

omit h in
lemma Here.same {C : P.Chart r v} (hx : C.Here m x) (hy : C.Here m y) : m.same J x y :=
  fun i hi => (hx.2 i hi).trans (hy.2 i hi).symm

lemma change_small (hx : C.Here m x) :
    ‖C.change x‖ ≤ u^(-(90*(corePower r:ℤ))) := by
  rw [change,coords_norm C.base.unit]
  exact (P.matrix_max h hx.1 C.active hx.2 (width_pos h).le
    (P.nearby hx.1 C.active hx.2)).trans (h.mult (width_pos h).le le_rfl
      (le_refl (width u r)) (by have := degree_large r; omega))

lemma change_lip (hx : C.Here m x) (hy : C.Here m y)
    {a : ℝ} (ha : 0 ≤ a) (hh : ∀ z ∈ J, |x z-y z| ≤ a) :
    ‖C.change x-C.change y‖ ≤ u^(2:ℤ)*a := by
  rw [change,change,← coords_sub,sub_sub_sub_cancel_right,coords_norm C.base.unit]
  exact P.matrix_max h hx.1 hy.1 (hx.same hy) ha hh

end Chart

end CoreProblem

end Rotation

end Mbl.Heisenberg
