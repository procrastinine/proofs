module

public import Squeezing.MixedState

@[expose] public section

/-!
# Local moments of a common transverse readout

The readout $uY+vZ$ does not depend on the signs of the prepared
polarizations. It has zero first moment in each component, and the
second moment is determined by the one- and two-site spin traces.
-/

noncomputable section
namespace Squeezing.Mixed

open ChainOperators HybridCasimir Exchange ThermalQuench SignedReadout
open Conjecture GuardHilbert SpinTraces OAT CollectiveTraces
open scoped InnerProductSpace

def vector (u v : ℝ) (i j : Bool) : ℂ := (u:ℂ)*Y i j + (v:ℂ)*Z i j

theorem transverse_vector (N : ℕ) (u v : ℝ) :
    transverse N u v = ((1/2:ℝ):ℂ) • sumLocal N (vector u v) := by
  have he (i : Fin N) :
      localOp (vector u v) i = (u:ℂ) • localOp Y i + (v:ℂ) • localOp Z i := by
    apply ContinuousLinearMap.ext
    intro ψ
    apply PiLp.ext
    intro x
    change localOp (vector u v) i ψ x = (u:ℂ)*localOp Y i ψ x+(v:ℂ)*localOp Z i ψ x
    simp only [localOp_apply,vector,add_mul,Finset.sum_add_distrib,←mul_assoc,Finset.mul_sum]
  rw [transverse_split,y_halfSpin,z_halfSpin]
  simp only [sumLocal,halfSpin,he,Finset.sum_add_distrib,←Finset.smul_sum,
    smul_add,smul_smul,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat]
  rw [mul_comm (u:ℂ),mul_comm (v:ℂ)]

theorem conjugated_vector (s : Bool) (u v : ℝ) (i j : Bool) :
    conjugated s (vector u v) i j = ((u:ℂ)*sgn s)*Y i j + (v:ℂ)*Z i j := by
  have h : conjugated s (vector u v) i j =
      (u:ℂ)*conjugated s Y i j + (v:ℂ)*conjugated s Z i j := by
    unfold conjugated vector
    ring
  rw [h,signed_Y,signed_Z,mul_assoc (u:ℂ)]

theorem vector_zero (n : ℕ) (μ u v : ℝ) (s : Bool) :
    oneTrace n μ (conjugated s (vector u v)) = 0 := by
  calc
    _ = ((u:ℂ)*sgn s)*oneTrace n μ Y + (v:ℂ)*oneTrace n μ Z := by
      simp only [oneTrace,conjugated_vector,Fintype.sum_bool]
      ring
    _ = 0 := by rw [trace_Y,trace_Z]; ring

theorem vector_same (n : ℕ) (μ u v : ℝ) (s : Bool) :
    oneTrace n μ (conjugated s
      (fun a b => ∑ k,vector u v a k*vector u v k b)) = ((u^2+v^2:ℝ):ℂ) := by
  have he (a b : Bool) : (∑ k,vector u v a k*vector u v k b) =
      if a=b then ((u^2+v^2:ℝ):ℂ) else 0 := by
    cases a <;> cases b <;>
      norm_num [vector,Y,Z,sign] <;> ring_nf <;> simp [Complex.I_sq]
  calc
    _ = ((u^2+v^2:ℝ):ℂ) * oneTrace n μ (conjugated s (readoutSq 0)) := by
      simp only [oneTrace,conjugated,he,readout_square]
      simp only [Fintype.sum_bool]
      norm_num
      ring
    _ = _ := by rw [signed_readout_same]; ring

theorem vector_distinct (n : ℕ) (μ u v : ℝ) (s t : Bool) :
    (twoTrace n μ (conjugated s (vector u v)) (conjugated t (vector u v))).re =
      (sgn s*sgn t) * (u^2*(twoYY n μ).re) +
      (sgn s+sgn t) * (u*v*(twoYZ n μ).re) := by
  have he : twoTrace n μ (conjugated s (vector u v)) (conjugated t (vector u v)) =
      ((u:ℂ)*sgn s)*((u:ℂ)*sgn t)*twoTrace n μ Y Y +
      ((u:ℂ)*sgn s)*(v:ℂ)*twoTrace n μ Y Z +
      ((u:ℂ)*sgn t)*(v:ℂ)*twoTrace n μ Z Y + (v:ℂ)^2*twoTrace n μ Z Z := by
    simp only [twoTrace,conjugated_vector,Fintype.sum_bool]
    ring
  rw [he,trace_YY,trace_YZ,trace_ZY,trace_ZZ,mul_zero,add_zero]
  simp only [←Complex.ofReal_mul,Complex.add_re,Complex.re_ofReal_mul]
  ring

theorem transverse_zero (n : ℕ) (μ u v : ℝ) (b : Config (n+2)) :
    expval (transverse (n+2) u v) (twisted b μ) = 0 := by
  rw [transverse_vector,expval_rsmul]
  simp [expval,sumLocal,sum_apply,inner_sum,signed_one,vector_zero]

theorem pair_moment (n : ℕ) (μ u v : ℝ) (b : Config (n+2)) (i j : Fin (n+2)) :
    (⟪twisted b μ,localOp (vector u v) i (localOp (vector u v) j (twisted b μ))⟫_ℂ).re =
      if i=j then u^2+v^2 else
        (sgn (b i)*sgn (b j)) * (u^2*(twoYY n μ).re) +
        (sgn (b i)+sgn (b j)) * (u*v*(twoYZ n μ).re) := by
  split_ifs with hij
  · subst j
    rw [same_site,signed_one,vector_same,Complex.ofReal_re]
  · rw [signed_two n b μ _ _ _ _ hij,vector_distinct]

end Squeezing.Mixed
