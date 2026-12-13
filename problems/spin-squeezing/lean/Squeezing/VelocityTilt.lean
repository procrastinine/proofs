module

public import Squeezing.VelocityEntropy
public import Squeezing.VelocitySeries

@[expose] public section

/-!
# Real exponential weights and unitary rotations

The columns used in the Gibbs comparison are energy eigenvectors after
multiplication by exp(xD/2) and a common unitary rotation. Their mass
and fourth moment are precisely the two moment generating functions.
-/

noncomputable section
namespace Squeezing.Velocity
open GuardHilbert TowerIdentity ChainOperators Ward HybridGibbs Conjecture
  QuarticThermal.Distance
open scoped InnerProductSpace

variable {N : ℕ} {H B D : Op N} {β : ℝ}
  {ι : Type*} [Fintype ι] {b : OrthonormalBasis ι ℂ (Space N)} {E : ι → ℝ}

def turn (B : Op N) (t : ℝ) : Op N := expo B (-((t:ℂ)*Complex.I))
def tilt (D : Op N) (x : ℝ) : Op N := expo D ((x/2:ℝ):ℂ)
def mgf (H D : Op N) (β x : ℝ) : ℝ := gibbs H (expo D (x:ℂ)) β
def rows (b : OrthonormalBasis ι ℂ (Space N)) (B D : Op N) (t x : ℝ) (j : ι) :=
  turn B t (tilt D x (b j))

theorem move (h : B.toLinearMap.IsSymmetric) (z : ℂ) (u v : Space N) :
    inner ℂ (expo B z u) v = inner ℂ u (expo B (star z) v) := by
  have hs : star B = B := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr h
  rw [←ContinuousLinearMap.adjoint_inner_right,←ContinuousLinearMap.star_eq_adjoint,
    expo,NormedSpace.star_exp,star_smul,hs]
  rfl

theorem inverse (B : Op N) (z : ℂ) (v : Space N) : expo B (-z) (expo B z v) = v := by
  rw [←mul_apply_eq_comp,←expo_add,neg_add_cancel,expo_zero,one_apply_eq_self]

theorem turn_move (h : B.toLinearMap.IsSymmetric) (t : ℝ) (u v : Space N) :
    inner ℂ (turn B t u) v = inner ℂ u (expo B ((t:ℂ)*Complex.I) v) := by
  rw [turn,move h,Complex.star_def,map_neg,map_mul,Complex.conj_ofReal,Complex.conj_I,
    mul_neg,neg_neg]

theorem turn_inner (h : B.toLinearMap.IsSymmetric) (t : ℝ) (u v : Space N) :
    inner ℂ (turn B t u) (turn B t v) = inner ℂ u v := by
  rw [turn_move h,turn,←mul_apply_eq_comp,←expo_add,add_neg_cancel,expo_zero,one_apply_eq_self]

theorem turn_norm (h : B.toLinearMap.IsSymmetric) (t : ℝ) (u : Space N) :
    ‖turn B t u‖^2 = ‖u‖^2 := by
  rw [←norm_square,turn_inner h,norm_square]

theorem tilt_inner (h : D.toLinearMap.IsSymmetric) (x : ℝ) (u v : Space N) :
    inner ℂ (tilt D x u) (tilt D x v) = inner ℂ u (expo D (x:ℂ) v) := by
  rw [tilt,move h,Complex.star_def,Complex.conj_ofReal,←mul_apply_eq_comp,←expo_add,
    ←Complex.ofReal_add,add_halves]

theorem tilt_norm (h : D.toLinearMap.IsSymmetric) (x : ℝ) (u : Space N) :
    ‖tilt D x u‖^2 = expval (expo D (x:ℂ)) u := by
  rw [←norm_square,tilt_inner h]
  rfl

theorem mass_eq (he : ∀ i, H (b i) = (E i:ℂ) • b i)
    (hb : B.toLinearMap.IsSymmetric) (hd : D.toLinearMap.IsSymmetric) (β t x : ℝ) :
    mass E β (rows b B D t x) = mgf H D β x := by
  simp only [mass,mgf,gibbs_basis he,rows,turn_norm hb,tilt_norm hd]

theorem fourth_eq (he : ∀ i, H (b i) = (E i:ℂ) • b i)
    (hb : B.toLinearMap.IsSymmetric) (hd : D.toLinearMap.IsSymmetric) (β t x : ℝ) :
    fourth E β (rows b B D t x) = mgf H D β (2*x) := by
  rw [fourth,mgf,gibbs_basis he]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [←tilt_norm hd]
  have ht : tilt D (2*x) = expo D (x:ℂ) := by rw [tilt,mul_div_cancel_left₀ _ (by norm_num)]
  rw [ht,←b.sum_sq_norm_inner_right]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [norm_inner_symm,rows,rows,turn_inner hb,tilt_inner hd]

theorem mgf_pos (he : ∀ i, H (b i) = (E i:ℂ) • b i) [Nonempty ι]
    (hd : D.toLinearMap.IsSymmetric) (β x : ℝ) : 0 < mgf H D β x := by
  rw [mgf,gibbs_basis he]
  refine Finset.sum_pos (fun j _ => mul_pos (law_pos _ _ _) ?_) Finset.univ_nonempty
  rw [←tilt_norm hd]
  apply sq_pos_of_pos
  apply norm_pos_iff.mpr
  intro hz
  have h := inverse D ((x/2:ℝ):ℂ) (b j)
  rw [show expo D ((x/2:ℝ):ℂ) (b j) = 0 from hz,map_zero] at h
  exact b.orthonormal.ne_zero j h.symm

theorem mgf_zero (he : ∀ i, H (b i) = (E i:ℂ) • b i) [Nonempty ι] (D : Op N) (β : ℝ) :
    mgf H D β 0 = 1 := by
  rw [mgf,gibbs_basis he,Complex.ofReal_zero,expo_zero]
  simp only [expval,one_apply_eq_self,norm_square,b.norm_eq_one,one_pow,mul_one,sum_law]

theorem row_transport (he : ∀ i, H (b i) = (E i:ℂ) • b i) [Nonempty ι]
    (hb : B.toLinearMap.IsSymmetric) (hd : D.toLinearMap.IsSymmetric) (β t x : ℝ) :
    β*drop H E β (rows b B D t x)/mgf H D β x ≤
      Real.log (mgf H D β (2*x)) - 2*Real.log (mgf H D β x) := by
  have h := transport he (β:=β) (rows b B D t x)
    (by rw [mass_eq he hb hd]; exact mgf_pos he hd _ _)
  rwa [mass_eq he hb hd,fourth_eq he hb hd] at h

end Squeezing.Velocity
