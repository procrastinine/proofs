module

public import Kpz.Profile.WaveSchurEvolution
public import Kpz.Profile.WaveSchurBlockDerivative

/-!
# A unitary propagator for the rotation
-/

@[expose] public section

noncomputable section

namespace Kpz.Profile.Schur.HalfLine

open Filter Set MeasureTheory Real
open scoped Topology

namespace Propagator

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : ℝ → Op H} {x M : ℝ}


variable (hc : ContinuousOn S (Ici 0)) (hm : 0 ≤ M) (hb : ∀ t, 0 ≤ t → ‖S t‖ ≤ M)
    (hs : ∀ t, 0 ≤ t → star (S t) = -S t)

local instance : StarModule ℝ (Op H) := realStar H

include hc hm hb hs

lemma coisometry (hx : 0 ≤ x) : move S x * star (move S x) = 1 := by
  have h (t : ℝ) (ht : 0 ≤ t) :
      HasDerivWithinAt (fun u => move S u * star (move S u)) 0 (Ici 0) t := by
    have hd := (derivative hc hm hb ht).hasDerivWithinAt (s:=Ici (0:ℝ))
    refine (hd.mul hd.star).congr_deriv ?_
    rw [star_mul,hs t ht,neg_mul,mul_neg,mul_assoc,add_neg_cancel]
  simpa only [initial,star_one,mul_one] using constant h hx

variable [Nontrivial H]

lemma norm (hx : 0 ≤ x) : ‖move S x‖ = 1 := by
  have h := CStarRing.norm_self_mul_star (x:=move S x)
  rw [coisometry hc hm hb hs hx,norm_one] at h
  nlinarith [norm_nonneg (move S x)]

theorem unitary (hx : 0 ≤ x) : move S x ∈ _root_.unitary (Op H) := by
  rw [Unitary.mem_iff]
  refine ⟨?_, coisometry hc hm hb hs hx⟩
  let T := fun t => star (move S t) * move S t - 1
  have hd (t : ℝ) (ht : 0 ≤ t) : HasDerivWithinAt T (bracket (T t) (S t)) (Ici 0) t := by
    have h := (derivative hc hm hb ht).hasDerivWithinAt (s:=Ici (0:ℝ))
    refine ((h.star.mul h).sub_const 1).congr_deriv ?_
    rw [star_mul,hs t ht]
    unfold T bracket
    noncomm_ring
  have ht (t : ℝ) (ht : 0 ≤ t) : ‖T t‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans ((add_le_add_left (norm_mul_le _ _) _).trans ?_)
    rw [norm_star,norm hc hm hb hs ht,norm_one]
    norm_num
  have ht' (t : ℝ) (ht : 0 ≤ t) : ‖bracket (T t) (S t)‖ ≤ (2*M)*‖T t‖ := by
    refine (norm_sub_le _ _).trans ?_
    have hu := mul_le_mul_of_nonneg_right (hb t ht) (norm_nonneg (T t))
    linarith only [hu,norm_mul_le (T t) (S t),norm_mul_le (S t) (T t)]
  exact sub_eq_zero.mp (strong_zero (B:=2) (C:=2*M) (T:=T) (T':=fun t => bracket (T t) (S t))
    (by norm_num) (by positivity) (fun t ht => strong (hd t ht)) (by simp [T,initial]) ht ht' hx)

theorem conjugate {A : ℝ → Op H}
    (ha : ∀ t, 0 ≤ t → HasDerivWithinAt A (bracket (A t) (S t)) (Ici 0) t)
    (hx : 0 ≤ x) : star (move S x) * A 0 * move S x = A x := by
  have h (t : ℝ) (ht : 0 ≤ t) : HasDerivWithinAt
      (fun u => move S u * A u * star (move S u)) 0 (Ici 0) t := by
    have hd := (derivative hc hm hb ht).hasDerivWithinAt (s:=Ici (0:ℝ))
    refine ((hd.mul (ha t ht)).mul hd.star).congr_deriv ?_
    rw [star_mul,hs t ht]
    simp only [bracket,Pi.mul_apply]
    noncomm_ring
  have he := constant h hx
  rw [initial,star_one,one_mul,mul_one] at he
  rw [← he,← mul_assoc,← mul_assoc,Unitary.star_mul_self_of_mem (unitary hc hm hb hs hx),
    one_mul,mul_assoc,Unitary.star_mul_self_of_mem (unitary hc hm hb hs hx),mul_one]

end Propagator

end Kpz.Profile.Schur.HalfLine
