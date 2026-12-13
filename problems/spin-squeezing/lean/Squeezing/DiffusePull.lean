module

public import Squeezing.DiffuseForces
public import Squeezing.VelocityPath

@[expose] public section

/-!
# Differentiating first and second commutators in a moving frame
-/

noncomputable section
namespace Squeezing.DiffuseSpin
open Filter ChainOperators Exchange Mixed
open scoped Topology InnerProductSpace

variable {N : ℕ} {p : ℝ}

open GraphEnergy SpinTraces HybridCasimir OAT TowerIdentity Velocity GuardHilbert Conjecture
open Ward hiding ad
variable {H A : Op N} {k : ℕ} {J R t : ℝ}

theorem skew (A B : Op N) : ad A B = -ad B A := by rw [ad_eq,ad_eq,neg_sub]

theorem ad_scale (A B : Op N) (z : ℂ) : ad (z • A) B = z • ad A B := by
  rw [ad_eq,ad_eq,GibbsSymmetry.scalar_mul,GibbsSymmetry.mul_scalar,smul_sub]

theorem ad_deriv {f g : ℝ → Op N} {A B : Op N}
    (hf : HasDerivAt f A t) (hg : HasDerivAt g B t) :
    HasDerivAt (fun u => ad (f u) (g u)) (ad A (g t) + ad (f t) B) t := by
  simp only [ad_eq]
  convert! (hf.mul hg).sub (hg.mul hf) using 1
  abel

theorem translated (h : H.toLinearMap.IsSymmetric) (A B : Op N) (s : ℝ) :
    translate H (ad A B) s = ad (translate H A s) (translate H B s) :=
  translate_comm h A B s

theorem propagate_back (h : H.toLinearMap.IsSymmetric) (s : ℝ) :
    propagator H (-s) = star (propagator H s) := by
  have hs : star H = H := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr h
  rw [propagator,propagator,NormedSpace.star_exp,star_smul,hs,
    Complex.star_def,map_mul,map_neg,Complex.conj_I,Complex.conj_ofReal,Complex.ofReal_neg]
  simp

theorem inverse (h : H.toLinearMap.IsSymmetric) (A : Op N) (s : ℝ) :
    translate H (translate H A (-s)) s = A := by
  have hu := (Unitary.mem_iff.mp (propagator_unitary h s)).1
  rw [translate,translate,propagate_back h,star_star,←mul_assoc,←mul_assoc,hu,one_mul,
    mul_assoc,hu,mul_one]

theorem isometry (h : H.toLinearMap.IsSymmetric) (A : Op N) (s : ℝ) :
    ‖translate H A s‖ = ‖A‖ := by
  refine le_antisymm (translate_norm h) ?_
  have hm := translate_norm (B:=translate H A (- -s)) (t:=-s) h
  rwa [inverse h,neg_neg] at hm

def back (H U : Op N) (s : ℝ) := translate H U (-s)

theorem back_deriv (h : H.toLinearMap.IsSymmetric) (U : Op N) (s : ℝ) :
    HasDerivAt (back H U) (Complex.I • back H (ad U H) s) s := by
  have he := (derivative_at h U (0-s)).comp_const_sub 0 s
  change HasDerivAt _ (-translate H (Complex.I • ad H U) (0-s)) _ at he
  rw [translate_smul,skew,show translate H (-ad U H) (0-s) =
    -translate H (ad U H) (0-s) by rw [←zero_sub,translate_sub,show translate H 0 (0-s) = 0 by rw [translate,mul_zero,zero_mul],zero_sub],smul_neg,neg_neg] at he
  simp only [zero_sub] at he
  exact he

def pull (H A U : Op N) (s : ℝ) := ad (back H U s) A

theorem pull_deriv (h : H.toLinearMap.IsSymmetric) (A U : Op N) (s : ℝ) :
    HasDerivAt (pull H A U) (Complex.I • pull H A (ad U H) s) s := by
  have he := ad_deriv (back_deriv h U s) (hasDerivAt_const s A)
  rw [map_zero,add_zero,ad_scale] at he
  exact he

theorem pull_norm (h : H.toLinearMap.IsSymmetric) (A U : Op N) (s : ℝ) :
    ‖pull H A U s‖ = ‖ad U (translate H A s)‖ := by
  rw [←isometry h (pull H A U s) s,pull,translated h,back,inverse h]

def pair (H A U V : Op N) (s : ℝ) := ad (back H V s) (pull H A U s)

def rate (H A U V : Op N) (s : ℝ) :=
  Complex.I • pair H A U (ad V H) s + Complex.I • pair H A (ad U H) V s

theorem pair_deriv (h : H.toLinearMap.IsSymmetric) (A U V : Op N) (s : ℝ) :
    HasDerivAt (pair H A U V) (rate H A U V s) s := by
  have he := ad_deriv (back_deriv h V s) (pull_deriv h A U s)
  rw [ad_scale,map_smul] at he
  exact he

theorem pair_norm (h : H.toLinearMap.IsSymmetric) (A U V : Op N) (s : ℝ) :
    ‖pair H A U V s‖ = ‖ad V (ad U (translate H A s))‖ := by
  rw [←isometry h (pair H A U V s) s,pair,pull,translated h,translated h,
    back,back,inverse h,inverse h]

theorem jacobi (A B C : Op N) : ad A (ad B C) = ad B (ad A C) + ad (ad A B) C := by
  simp only [ad_eq,mul_sub,sub_mul,mul_assoc]
  abel

theorem rate_bound (h : H.toLinearMap.IsSymmetric) (A U V : Op N) (s : ℝ) :
    ‖rate H A U V s‖ ≤ ‖ad (ad V H) (ad U (translate H A s))‖ +
      ‖ad (ad U H) (ad V (translate H A s))‖ + ‖ad (ad V (ad U H)) (translate H A s)‖ := by
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,Complex.norm_I,one_mul,one_mul,pair_norm h,pair_norm h,
    jacobi V (ad U H),add_assoc]
  exact add_le_add le_rfl (norm_add_le _ _)

end Squeezing.DiffuseSpin
