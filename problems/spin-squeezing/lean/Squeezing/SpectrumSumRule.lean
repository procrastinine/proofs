module

public import Squeezing.SpectrumSpin

@[expose] public section

/-!
# A double commutator as a sum over energy differences
-/

noncomputable section
namespace Squeezing.RotationSpectrum
open Filter
open scoped Topology

open ChainOperators GuardHilbert Conjecture HybridGibbs
open scoped InnerProductSpace
variable {N : ℕ} {r ε β : ℝ}

namespace Magnet

variable (m : Magnet N)

def curvature (T : Op N) := star T*m.deriv T - m.deriv T*star T

namespace Frame

variable {m} (b : m.Frame)

theorem entry_star (T : Op N) (i j : b.ι) :
    b.entry (star T) j i = (starRingEnd ℂ) (b.entry T i j) := by
  rw [entry,entry,ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_right,
    inner_conj_symm]

theorem entry_mul (T U : Op N) (i : b.ι) :
    expval (T*U) (b.B i) = ∑ j, (b.entry T j i*b.entry U i j).re := by
  rw [←Complex.re_sum]
  change (⟪b.B i,T (U (b.B i))⟫_ℂ).re = _
  rw [←ContinuousLinearMap.adjoint_inner_left,←b.B.sum_inner_mul_inner]
  simp only [ContinuousLinearMap.adjoint_inner_left,entry]

theorem entry_energy (T : Op N) (i j : b.ι) :
    (b.entry (star T) j i*b.entry (m.deriv T) i j).re =
      (b.E j-b.E i) * ‖b.entry T i j‖^2 := by
  rw [b.entry_star,b.entry_deriv,mul_left_comm,mul_comm _ (b.entry T i j),Complex.mul_conj,Complex.re_ofReal_mul,
    Complex.ofReal_re,Complex.normSq_eq_norm_sq]

theorem sum_rule (T : Op N) (β : ℝ) :
    gibbs m.H (m.curvature T) β =
    ∑ i, ∑ j, (b.prob β i-b.prob β j)*(b.E j-b.E i)*‖b.entry T i j‖^2 := by
  rw [curvature,GibbsSymmetry.gibbs_sub,b.weighted,b.weighted]
  simp only [b.entry_mul,Finset.mul_sum]
  rw [Finset.sum_comm (f:=fun i j => b.prob β i*
    (b.entry (m.deriv T) j i*b.entry (star T) i j).re),←Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [←Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_comm (b.entry (m.deriv T) i j),b.entry_energy]
  ring

include b in
theorem upper (T : Op N) (β : ℝ) : gibbs m.H T β ≤ ‖T‖ := by
  rw [b.weighted]
  have he := b.prob_sum β
  have h := Finset.sum_le_sum (s:=Finset.univ) (fun i _ =>
    mul_le_mul_of_nonneg_left ((le_abs_self _).trans
      (abs_expval_le T (b.B i) (b.B.norm_eq_one i))) (b.prob_pos β i).le)
  rwa [←Finset.sum_mul,he,one_mul] at h

end Frame

end Magnet

end Squeezing.RotationSpectrum
