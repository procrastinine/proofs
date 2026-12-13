module

public import Quench.Protocol.Drives
public import Mathlib.MeasureTheory.Integral.Pi

/-!
# Successive imaginary-time gaps

The first gap starts at zero. Changing from angles to these ordinary
gaps is a triangular map of determinant one. This lets us integrate
a product of one-gap majorants without a simplex integral.
-/

@[expose] public section
noncomputable section

open Filter Set Topology Complex

namespace Quench.Protocol

open MeasureTheory

variable {n : ℕ} {x : Angles n}

def previous (x : Angles n) (i : Fin n) :=
  if _h : i.val = 0 then 0 else x ⟨i.val-1,by omega⟩

def gaps (n : ℕ) : Angles n →ₗ[ℝ] Angles n where
  toFun x i := x i - previous x i
  map_add' x y := by
    ext i
    simp only [previous,Pi.add_apply]
    split <;> ring
  map_smul' c x := by
    ext i
    simp only [previous,Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
    split <;> ring

theorem gaps_apply (x : Angles n) (i : Fin n) : gaps n x i = x i - previous x i := rfl

theorem previous_zero (x : Angles (n+1)) : previous x 0 = 0 := by simp [previous]

theorem previous_succ (x : Angles (n+1)) (i : Fin n) : previous x i.succ = x i.castSucc := by
  simp [previous]
  rfl

theorem Ordered.gaps_pos (ho : Ordered x) (i : Fin n) : 0 < gaps n x i := by
  rw [gaps_apply,sub_pos]
  unfold previous
  split
  · exact (ho.2 i).1
  apply ho.1
  change i.val - 1 < i.val
  omega

theorem Ordered.sum_gaps_lt (ho : Ordered x) : (∑ i, gaps n x i) < 1 := by
  cases n with
  | zero => simp
  | succ m =>
    simp only [gaps_apply,Finset.sum_sub_distrib]
    rw [Fin.sum_univ_castSucc x,Fin.sum_univ_succ (previous x)]
    simp only [previous_zero,previous_succ,zero_add,add_sub_cancel_left]
    exact (ho.2 _).2

theorem gaps_det (n : ℕ) : LinearMap.det (gaps n) = 1 := by
  have h (i j : Fin n) (hij : i ≤ j) : previous (Pi.single j 1) i = 0 := by
    unfold previous
    split
    · rfl
    rw [Pi.single_apply]
    split
    · rename_i he
      have hi : i.val - 1 = j.val := congrArg Fin.val he
      omega
    rfl
  have ht : (LinearMap.toMatrix' (gaps n)).IsLowerTriangular := by
    intro i j hij
    change i < j at hij
    rw [LinearMap.toMatrix'_apply,gaps_apply,h i j hij.le,Pi.single_apply,ite_eq_right hij.ne,
      sub_zero]
  rw [← LinearMap.det_toMatrix',Matrix.det_of_isLowerTriangular _ ht]
  exact Finset.prod_eq_one fun i _ => by
    rw [LinearMap.toMatrix'_apply,gaps_apply,h i i le_rfl,Pi.single_eq_same,sub_zero]

theorem gaps_preserve (n : ℕ) : MeasurePreserving (gaps n) volume volume where
  measurable := (gaps n).continuous_of_finiteDimensional.measurable
  map_eq := by
    rw [Real.map_linearMap_volume_pi_eq_smul_volume_pi (by rw [gaps_det]; exact one_ne_zero)]
    simp [gaps_det]

variable {f : ℝ → ℝ}

theorem gaps_integrable (hf : Integrable f) (n : ℕ) :
    Integrable (fun x : Angles n => ∏ i, f (gaps n x i)) := by
  have h : Integrable (fun x : Angles n => ∏ i, f (x i)) :=
    Integrable.fintype_prod (μ := fun _ : Fin n => volume) (f := fun _ => f) (fun _ => hf)
  exact ((gaps_preserve n).integrable_comp h.aestronglyMeasurable).mpr h

theorem gaps_integral (hf : Integrable f) (n : ℕ) :
    (∫ x : Angles n, ∏ i, f (gaps n x i)) = (∫ t, f t)^n := by
  have h : Integrable (fun x : Angles n => ∏ i, f (x i)) :=
    Integrable.fintype_prod (μ := fun _ : Fin n => volume) (f := fun _ => f) (fun _ => hf)
  rw [← integral_map (gaps_preserve n).measurable.aemeasurable (f := fun x => ∏ i, f (x i))
    (by rw [(gaps_preserve n).map_eq]; exact h.aestronglyMeasurable),(gaps_preserve n).map_eq]
  exact (integral_fintype_prod_eq_prod (μ := fun _ : Fin n => volume) (fun _ => f)).trans
    (by simp)

end Quench.Protocol
end
