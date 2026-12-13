module

public import Mbl.Heisenberg.Preparation.Basis
public import Mbl.Heisenberg.Preparation.Linearization

/-!
# A single separating field for each pair of levels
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

lemma slope_linear {A : Op I} (f : Frame A) (B G : Op I) (a : ℂ) (s : Config I) :
    f.slope (B-a • G) s = f.slope B s - a * f.slope G s := by
  rw [Frame.slope,coords_sub,Matrix.sub_apply]
  simp only [Frame.slope,coords,mul_smul_comm,smul_mul_assoc,Matrix.smul_apply,smul_eq_mul]

lemma slope_velocity {x : Sample} (f : Frame (P.matrix x)) (s : Config I) :
    f.slope (P.velocity r x v) s =
      ∑ i : ↥I, (v i:ℂ) * f.slope (P.generator r x i) s := by
  simp only [Frame.slope,velocity,coords,Finset.mul_sum,Finset.sum_mul,
    mul_smul_comm,smul_mul_assoc,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]

lemma reference_error (f : Frame (P.matrix x)) (g : Frame (P.matrix y))
    (w : Frame (P.matrix z)) (a : ℝ) (G : Op I)
    (hf : ‖f.U - w.U‖ ≤ increment u r) (hg : ‖g.U - w.U‖ ≤ increment u r)
    (he : 2 * increment u r ≤ 1/2) (i : Config I) :
    ‖((f.E i-g.E i:ℝ):ℂ) - (a:ℂ) * w.slope G i‖ ≤
    6 * increment u r * ‖P.matrix x-P.matrix y‖ +
      ‖P.matrix x-P.matrix y - (a:ℂ) • G‖ := by
  have ht := dist_triangle ((f.E i-g.E i:ℝ):ℂ) (w.slope (P.matrix x-P.matrix y) i)
    ((a:ℂ) * w.slope G i)
  simp only [dist_eq_norm,← slope_linear] at ht
  exact ht.trans (add_le_add (f.energy_secant g w hf hg he i) (w.slope_norm _ _))

namespace Chart

variable {P} (C : P.Chart r v)

def coefficient (p : ↥I) (s : Config I) :=
  C.base.slope (P.generator r C.center p) s

include h

lemma pivot_site (hv : Unit J v) (s t : Config I) (hst : s ≠ t) :
    ∃ p : ↥I, u^(-(corePower r:ℤ)-2) ≤ ‖C.coefficient p s-C.coefficient p t‖ := by
  by_contra! hn
  have hh := (C.regular s t hst).2
  rw [slope_velocity,slope_velocity,← sum_sub_distrib] at hh
  suffices u^(-(corePower r:ℤ)) ≤ u^(-(corePower r:ℤ)-1) from
    (h.zlt (by omega)).not_ge this
  refine (hh.trans (norm_sum_le _ _)).trans ?_
  calc
    _ ≤ ∑ _p : ↥I, u^(-(corePower r:ℤ)-2) := sum_le_sum fun p _ => by
      rw [← mul_sub,norm_mul,complex_norm_real]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hv _ (P.left_subset p.property))).trans
        (hn p).le
    _ ≤ _ := by
      rw [sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul]
      exact h.raise (h.card_le P.left_subset) (by omega)

lemma slope_error (hx : C.Here m x) (hy : C.Here m y) (p : ↥I) (i : Config I) :
    ‖((C.level x i-C.level y i:ℝ):ℂ) - ((x p-y p:ℝ):ℂ) * C.coefficient p i‖ ≤
      14 * spread ((I ∪ M).erase p.val) x y + 14 * increment u r * |x p-y p| := by
  have hd := P.nearby hx.1 hy.1 (hx.same hy)
  have ht := P.reference_error (C.eval h hx) (C.eval h hy) C.base (x p-y p)
    (P.generator r C.center p) (C.near_reference h hx) (C.near_reference h hy)
    (small_increment h) i
  have ha := P.linearization h hx.1 hy.1 C.active hd (P.nearby hy.1 C.active hy.2) p
  have hb := P.matrix_sum h hx.1 (P.active_subset hy.1) (fun z hz => hd z (P.subset hz))
  have hp : p.val ∈ I ∪ M := mem_union_left _ p.property
  have he : spread (I ∪ M) x y = spread ((I ∪ M).erase p.val) x y + |x p - y p| :=
    (sum_erase_add _ _ hp).symm
  rw [he] at hb
  refine ht.trans ((add_le_add (mul_le_mul_of_nonneg_left hb
    (mul_nonneg (by norm_num) (increment_pos h).le)) ha).trans ?_)
  have hm : increment u r ≤ 1 := (increment_le h).trans (h.zunit (by decide))
  linarith [mul_le_of_le_one_left (spread_nonneg ((I ∪ M).erase p.val) x y) hm]

end Chart

end CoreProblem

end Rotation

end Mbl.Heisenberg
