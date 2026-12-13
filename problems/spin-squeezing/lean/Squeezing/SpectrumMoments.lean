module

public import Squeezing.SpectrumMatrix

@[expose] public section

/-!
# Static trace bounds for the joint spectrum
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

def deriv (T : Op N) := m.H*T-T*m.H
def D : Op N := m.deriv m.A
def width (T : Op N) := star T*T + T*star T
def gapMoment (β : ℝ) := gibbs m.H (width m.D) β
def radial (β : ℝ) := gibbs m.H (star (star m.A*m.A-1)*(star m.A*m.A-1)) β

theorem expval_sq (A : Op N) (v : Space N) : expval (star A*A) v = ‖A v‖^2 := by
  change (⟪v,star A (A v)⟫_ℂ).re = _
  rw [ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_right]
  exact (@norm_sq_eq_re_inner ℂ _ _ _ _ (A v)).symm

theorem expval_sub (A T : Op N) (v : Space N) :
    expval (A-T) v = expval A v - expval T v := by
  simp only [expval,sub_apply,inner_sub_right,Complex.sub_re]

namespace Frame

variable {m} (b : m.Frame)

theorem square (T : Op N) (i : b.ι) :
    ∑ j, ‖b.entry T i j‖^2 = expval (star T*T) (b.B i) := by
  rw [expval_sq]
  exact b.B.sum_sq_norm_inner_right _

theorem reverse_square (T : Op N) (i : b.ι) :
    ∑ j, ‖b.entry T j i‖^2 = expval (T*star T) (b.B i) := by
  have he := expval_sq (star T) (b.B i)
  rw [star_star] at he
  rw [he,ContinuousLinearMap.star_eq_adjoint,←b.B.sum_sq_norm_inner_left]
  simp only [entry,ContinuousLinearMap.adjoint_inner_left]

theorem abs_sq (T : Op N) :
    (∑ i, b.prob β i*|expval T (b.B i)|)^2 ≤ gibbs m.H (star T*T) β := by
  have hp : ∀ i, 0 ≤ b.prob β i := fun i => (b.prob_pos β i).le
  have hh := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset b.ι)
    (fun i => Real.sqrt (b.prob β i))
    (fun i => Real.sqrt (b.prob β i)*|expval T (b.B i)|)
  simp only [←mul_assoc,←sq,mul_pow,Real.sq_sqrt (hp _),b.prob_sum,one_mul] at hh
  rw [b.weighted]
  apply hh.trans
  refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hp i)
  rw [expval_sq]
  apply (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mpr
  exact (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans_eq
    (by rw [b.B.norm_eq_one,one_mul]))

variable (hβ : 0 < β) (hr : 0 < r) (he : 0 < ε)

theorem row (i : b.ι) :
    (b.data hβ hr he).row i = expval (star m.A*m.A) (b.B i) := b.square m.A i

theorem col (i : b.ι) :
    (b.data hβ hr he).col i = expval (m.A*star m.A) (b.B i) := b.reverse_square m.A i

theorem defect : (b.data hβ hr he).defect^2 ≤ m.radial β := by
  have heq : (b.data hβ hr he).defect =
      ∑ i, b.prob β i*|expval (star m.A*m.A-1) (b.B i)| := by
    unfold Gibbs.defect
    change (∑ i : b.ι, b.prob β i * |(b.data hβ hr he).row i - 1|) = _
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [b.row,expval_sub,show expval (1:Op N) (b.B i) = 1 by
      simpa using expval_sq (1:Op N) (b.B i)]
  rw [heq]
  exact b.abs_sq _

theorem asymmetry : (b.data hβ hr he).asymmetry ≤ ‖star m.A*m.A-m.A*star m.A‖ := by
  have hp := b.prob_sum β
  unfold Gibbs.asymmetry
  change (∑ i : b.ι, b.prob β i * |(b.data hβ hr he).row i - (b.data hβ hr he).col i|) ≤ _
  apply le_trans _ (show (∑ i, b.prob β i * ‖star m.A*m.A-m.A*star m.A‖) = _ from
    (Finset.sum_mul _ _ _).symm.trans (by rw [hp,one_mul])).le
  refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (b.prob_pos β i).le
  rw [b.row,b.col,←expval_sub]
  exact abs_expval_le _ _ (b.B.norm_eq_one i)

theorem forward (β : ℝ) (T : Op N) :
    gibbs m.H (star T*T) β = ∑ i, ∑ j, b.prob β i * ‖b.entry T i j‖^2 := by
  rw [b.weighted]
  simp only [←Finset.mul_sum,b.square]

theorem backward (β : ℝ) (T : Op N) :
    gibbs m.H (T*star T) β = ∑ i, ∑ j, b.prob β j * ‖b.entry T i j‖^2 := by
  rw [b.weighted,Finset.sum_comm]
  simp only [←Finset.mul_sum,b.reverse_square]

theorem symmetrized (β : ℝ) (T : Op N) :
    gibbs m.H (width T) β = ∑ i, ∑ j, (b.prob β i+b.prob β j) * ‖b.entry T i j‖^2 := by
  simp only [width,GibbsSymmetry.gibbs_add,b.forward,b.backward,add_mul,Finset.sum_add_distrib]

theorem entry_deriv (T : Op N) (i j : b.ι) :
    b.entry (m.deriv T) i j = ((b.E j-b.E i:ℝ):ℂ) * b.entry T i j := by
  change ⟪b.B j,m.H (T (b.B i)) - T (m.H (b.B i))⟫_ℂ = _
  have hs : ⟪m.H (b.B j),T (b.B i)⟫_ℂ = ⟪b.B j,m.H (T (b.B i))⟫_ℂ :=
    m.hH _ _
  rw [inner_sub_right,←hs,b.hE,b.hE,map_smul,inner_smul_left,inner_smul_right,
      Complex.conj_ofReal,Complex.ofReal_sub,sub_mul]
  rfl

theorem velocity (i j : b.ι) :
    b.entry m.D i j = ((b.E j-b.E i:ℝ):ℂ)*b.entry m.A i j := b.entry_deriv m.A i j

theorem gaps : (b.data hβ hr he).gaps = (β/(r*ε))^2*m.gapMoment β := by
  change (∑ i : b.ι, ∑ j : b.ι, (b.prob β i+b.prob β j)*‖b.entry m.A i j‖^2*
    (β/(r*ε)*(b.E j-b.E i))^2) = _
  rw [gapMoment,b.symmetrized,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [b.velocity,norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow (|_|),sq_abs]
  ring

end Frame

end Magnet

end Squeezing.RotationSpectrum
