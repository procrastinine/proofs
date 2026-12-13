module

public import Squeezing.Conjecture
public import Squeezing.SpinBath
public import Squeezing.CollectiveTraces

@[expose] public section


/-! # Longitudinal-field equivalence of squeezing dynamics

An added uniform longitudinal field commutes with an axially invariant
Hamiltonian. Its only action on the state at time t is a collective z rotation.
This file keeps the input state fixed and allows the transverse readout and
polarization direction to rotate together.
-/
noncomputable section
namespace Squeezing.FieldRotation
open ChainOperators Exchange GuardHilbert Protection
open scoped InnerProductSpace BigOperators

section Factorization
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem factor (K H : E →L[ℂ] E) (h : Commute K H) (t : ℝ) (ψ : E) :
    schrodinger (K+H) t ψ = schrodinger K t (schrodinger H t ψ) := by
  have hs : generator (K+H) = generator K + generator H := by
    ext x; change (-Complex.I) • (K x + H x) = _; rw [smul_add]; rfl
  have hh : Commute (generator K) (generator H) := by
    apply ContinuousLinearMap.ext; intro x
    have hc := congrArg (fun F : E →L[ℂ] E => F x) h.eq
    change K (H x) = H (K x) at hc
    change (-Complex.I) • K ((-Complex.I) • H x) = (-Complex.I) • H ((-Complex.I) • K x)
    rw [map_smul,map_smul,hc]
  change (NormedSpace.exp (t • generator (K+H))) ψ = _
  rw [hs,smul_add,Protection.exp_add_comm ((hh.smul_left t).smul_right t)]
  rfl
end Factorization

def phase {N : ℕ} (θ : ℝ) (x : Config N) : ℂ :=
  Complex.exp ((-(θ:ℂ)*Complex.I) * ∑ i, z x i)
def rot {N : ℕ} (θ : ℝ) : ChainOperators.Op N := diagonal (phase θ)

theorem field_state {N : ℕ} (H : ChainOperators.Op N) (hH : Commute H (jz N))
    (h t : ℝ) (ψ : Space N) :
    schrodinger (H+(h:ℂ) • jz N) t ψ = rot (h*t) (schrodinger H t ψ) := by
  have hc : Commute ((h:ℂ) • jz N) H := by
    apply ContinuousLinearMap.ext; intro v
    change (h:ℂ) • jz N (H v) = H ((h:ℂ) • jz N v)
    rw [map_smul, show jz N (H v) = H (jz N v) from congrArg (fun B : ChainOperators.Op N => B v) hH.symm.eq]
  rw [add_comm, factor _ _ hc]
  apply PiLp.ext; intro x
  change _ = phase (h*t) x * _
  have hh := Protection.diagonal_coordinate ((h:ℂ) • jz N) (EuclideanSpace.proj x)
    ((h:ℂ)*(∑ i,z x i)) (fun y => by change (h:ℂ)*((∑ i,z x i)*y x) = ((h:ℂ)*(∑ i,z x i))*y x; ring) (schrodinger H t ψ) t
  refine hh.trans ?_
  unfold phase
  push_cast
  congr 2
  ring

private theorem spin_double {N : ℕ} (x : Config N) :
    ((SpinBath.bathCharge x : ℝ) : ℂ) = 2*∑ i, z x i := by
  simp only [SpinBath.bathCharge, Complex.ofReal_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro i _
  unfold z
  split <;> norm_num

theorem phase_unit {N : ℕ} (θ : ℝ) (x : Config N) :
    star (phase θ x) * phase θ x = 1 := by
  have he : (∑ i,z x i) = ((SpinBath.bathCharge x : ℝ):ℂ)/2 := by
    apply (eq_div_iff (two_ne_zero' ℂ)).2
    rw [mul_comm,spin_double]
  simp only [phase, he]
  simp only [Complex.star_def, ←Complex.exp_conj, map_mul, map_neg, Complex.conj_ofReal,
    Complex.conj_I, map_div₀, map_ofNat, ←Complex.exp_add]
  ring_nf
  simp

theorem rot_inner {N : ℕ} (θ : ℝ) (v w : Space N) :
    ⟪rot θ v,rot θ w⟫_ℂ = ⟪v,w⟫_ℂ := by
  rw [PiLp.inner_apply, PiLp.inner_apply]
  apply Finset.sum_congr rfl; intro x _
  change (phase θ x * w x) * star (phase θ x * v x) = w x * star (v x)
  rw [star_mul]
  linear_combination (w x * star (v x)) * phase_unit θ x

/-- A spin along an arbitrary lab axis (u,v,w). -/
def spin {N : ℕ} (u v w : ℝ) : ChainOperators.Op N := (u:ℂ) • jx N + transverse N v w

private theorem flip_charge {N : ℕ} (x : Config N) (i : Fin N) :
    (∑ j, z ((flip i).symm x) j) = (∑ j, z x j) - 2*z x i := by
  classical
  have he : ∀ j ∈ (Finset.univ : Finset (Fin N)).erase i, z ((flip i).symm x) j = z x j := by
    intro j hj; have hn := Finset.ne_of_mem_erase hj; simp [z,ChainOperators.flip,hn]
  have hi : z ((flip i).symm x) i = -z x i := by
    simp [z,ChainOperators.flip]; split <;> simp_all <;> ring
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i), ← Finset.sum_erase_add _ (z x) (Finset.mem_univ i),
    Finset.sum_congr rfl he, hi]
  ring

private theorem phase_flip {N : ℕ} (θ : ℝ) (x : Config N) (i : Fin N) :
    phase θ ((flip i).symm x) =
    phase θ x * Complex.exp ((θ:ℂ)*Complex.I*(2*z x i)) := by
  unfold phase
  rw [flip_charge, ←Complex.exp_add]; congr 1; ring

private theorem onsite_rotation (θ u v w : ℝ) {N : ℕ} (i : Fin N) (ψ : Space N) (x : Config N) :
    (((Real.cos θ*u-Real.sin θ*v : ℝ):ℂ) • sx i +
      transverseSite i (Real.sin θ*u+Real.cos θ*v) w) (rot θ ψ) x =
      phase θ x * (((u:ℂ) • sx i + transverseSite i v w) ψ x) := by
  change ((Real.cos θ*u-Real.sin θ*v : ℝ):ℂ) * ((1/2:ℂ)*(phase θ ((flip i).symm x)*ψ ((flip i).symm x))) +
    z x i * ((w:ℂ)*(phase θ x*ψ x) + (-((Real.sin θ*u+Real.cos θ*v:ℝ):ℂ)*Complex.I)*
      (phase θ ((flip i).symm x)*ψ ((flip i).symm x))) = _
  change _ = phase θ x * ((u:ℂ)*((1/2:ℂ)*ψ ((flip i).symm x)) +
    z x i*((w:ℂ)*ψ x+(-(v:ℂ)*Complex.I)*ψ ((flip i).symm x)))
  rw [phase_flip]
  have hp : Complex.exp ((θ:ℂ)*Complex.I*(2*z x i)) =
      (if x i then Complex.cos (θ:ℂ) + Complex.sin (θ:ℂ)*Complex.I
       else Complex.cos (θ:ℂ) - Complex.sin (θ:ℂ)*Complex.I) := by
    cases hb : x i
    · have he : ((θ:ℂ)*Complex.I*(2*z x i)) = (-(θ:ℂ))*Complex.I := by
        simp [z,hb]; ring
      rw [he, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]; simp; ring
    · have he : ((θ:ℂ)*Complex.I*(2*z x i)) = (θ:ℂ)*Complex.I := by
        simp [z,hb]
      rw [he, Complex.exp_mul_I]; simp
  rw [hp]
  push_cast
  cases hb : x i
  · simp only [z,hb,Bool.false_eq_true,↓reduceIte]
    linear_combination (norm := (ring_nf; simp [Complex.I_sq]; try ring))
      ((u:ℂ) + (v:ℂ)*Complex.I)*phase θ x*ψ ((flip i).symm x)/2*
        Complex.sin_sq_add_cos_sq (θ:ℂ)
  · simp only [z,hb,↓reduceIte]
    linear_combination (norm := (ring_nf; simp [Complex.I_sq]; try ring))
      ((u:ℂ) - (v:ℂ)*Complex.I)*phase θ x*ψ ((flip i).symm x)/2*
        Complex.sin_sq_add_cos_sq (θ:ℂ)

private theorem spin_sum (N : ℕ) (u v w : ℝ) : spin (N:=N) u v w =
    ∑ i : Fin N, ((u:ℂ) • sx i + transverseSite i v w) := by
  simp only [spin,jx,transverse,Finset.smul_sum,Finset.sum_add_distrib]

/-- A rotated laboratory readout on the rotated state equals the rotation of
the original measured vector. This identity also applies to every raw moment. -/
theorem spin_rotate {N : ℕ} (θ u v w : ℝ) (ψ : Space N) :
    spin (Real.cos θ*u-Real.sin θ*v) (Real.sin θ*u+Real.cos θ*v) w (rot θ ψ) =
    rot θ (spin u v w ψ) := by
  rw [spin_sum,spin_sum]
  simp only [sum_apply,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact PiLp.ext (onsite_rotation θ u v w i ψ)

theorem mean_rotate {N : ℕ} (θ u v w : ℝ) (ψ : Space N) :
    expval (spin (Real.cos θ*u-Real.sin θ*v) (Real.sin θ*u+Real.cos θ*v) w) (rot θ ψ) =
    expval (spin u v w) ψ := by
  simp only [expval,spin_rotate,rot_inner]

/-- Full scaled variance (including subtraction of the squared mean) is
identical on corresponding axes. -/
theorem variance_rotate {N : ℕ} (θ u v w : ℝ) (ψ : Space N) :
    variance (spin (Real.cos θ*u-Real.sin θ*v) (Real.sin θ*u+Real.cos θ*v) w) (rot θ ψ) =
      variance (spin u v w) ψ := by
  simp only [variance,expval,ContinuousLinearMap.comp_apply,spin_rotate,rot_inner]

private theorem transverse_y (N : ℕ) (v : ℝ) :
    transverse N v 0 = (v:ℂ) • Conjecture.jy N := by
  simp only [transverse,Conjecture.jy,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ext ψ x
  change z x i * ((0:ℂ)*ψ x + (-(v:ℂ)*Complex.I)*flipUnitary i ψ x) =
    (v:ℂ)*(z x i*(0*ψ x+(-1*Complex.I)*flipUnitary i ψ x))
  ring

private theorem spin_xy {N : ℕ} (u v : ℝ) (ψ : Space N) :
    expval (spin u v 0) ψ = u*expval (jx N) ψ + v*expval (Conjecture.jy N) ψ := by
  unfold spin
  rw [transverse_y]
  change (inner ℂ ψ ((u:ℂ) • jx N ψ + (v:ℂ) • Conjecture.jy N ψ)).re = _
  simp only [inner_add_right, inner_smul_right, Complex.add_re, Complex.re_ofReal_mul,expval]

private theorem z_mean {N : ℕ} (θ : ℝ) (ψ : Space N) :
    expval (jz N) (rot θ ψ) = expval (jz N) ψ := by
  have h : jz N (rot θ ψ) = rot θ (jz N ψ) := by
    apply PiLp.ext
    intro x
    change _ * (phase θ x*ψ x) = phase θ x*(_*ψ x)
    ring
  simp only [expval,h,rot_inner]

private theorem witness_forward {N : ℕ} (θ q : ℝ) (ψ : Space N)
    (h : Conjecture.squeezeWitness ψ q) : Conjecture.squeezeWitness (rot θ ψ) q := by
  let x := expval (jx N) ψ
  let y := expval (Conjecture.jy N) ψ
  let z := expval (jz N) ψ
  let a := expval (jx N) (rot θ ψ)
  let b := expval (Conjecture.jy N) (rot θ ψ)
  let c := Real.cos θ
  let s := Real.sin θ
  have hx : c*a+s*b=x := by
    have hh := mean_rotate θ 1 0 0 ψ
    simpa [spin_xy,x,a,b,c,s] using! hh
  have hy : -s*a+c*b=y := by
    have hh := mean_rotate θ 0 1 0 ψ
    simpa [spin_xy,y,a,b,c,s] using! hh
  have hs : s^2+c^2=1 := Real.sin_sq_add_cos_sq θ
  have hm : a^2+b^2+z^2=x^2+y^2+z^2 := by
    rw [←hx,←hy]
    linear_combination -(a^2+b^2)*hs
  obtain ⟨hpos,u,v,w,hunit,hperp,hvar⟩ := h
  change 0 < x^2+y^2+z^2 at hpos
  change u*x+v*y+w*z=0 at hperp
  change (N:ℝ)*variance (spin u v w) ψ ≤ q*(x^2+y^2+z^2) at hvar
  unfold Conjecture.squeezeWitness
  dsimp only
  rw [z_mean]
  change 0 < a^2+b^2+z^2 ∧ _
  rw [hm]
  refine ⟨hpos,c*u-s*v,s*u+c*v,w,?_,?_,?_⟩
  · linear_combination hunit+(u^2+v^2)*hs
  · change (c*u-s*v)*a+(s*u+c*v)*b+w*z=0
    linear_combination u*hx+v*hy+hperp
  · change (N:ℝ)*variance (spin (c*u-s*v) (s*u+c*v) w) (rot θ ψ) ≤ q*(x^2+y^2+z^2)
    simpa only [c,s,variance_rotate] using! hvar

theorem rot_inverse {N : ℕ} (θ : ℝ) (ψ : Space N) : rot (-θ) (rot θ ψ) = ψ := by
  apply PiLp.ext; intro x
  change phase (-θ) x * (phase θ x*ψ x) = ψ x
  unfold phase
  rw [←mul_assoc,←Complex.exp_add]
  push_cast
  ring_nf
  simp

/-- The exact same threshold is achievable with or without the uniform
longitudinal field, for every finite N, t, input ket, and readout threshold. -/
theorem field_witness_iff {N : ℕ} (H : ChainOperators.Op N) (hH : Commute H (jz N))
    (h t q : ℝ) (ψ : Space N) :
    Conjecture.squeezeWitness (schrodinger (H+(h:ℂ) • jz N) t ψ) q ↔
      Conjecture.squeezeWitness (schrodinger H t ψ) q := by
  rw [field_state H hH h t ψ]
  constructor
  · intro hw
    simpa only [rot_inverse] using! witness_forward (-(h*t)) q _ hw
  · exact witness_forward (h*t) q _

end Squeezing.FieldRotation
