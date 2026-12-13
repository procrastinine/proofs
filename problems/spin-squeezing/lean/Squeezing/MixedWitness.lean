module

public import Squeezing.MixedCovariance

@[expose] public section

/-!
# One readout axis for the entire state

The normalized readout $Y-BZ$ has noise proportional to the determinant
of the transverse covariance. A matching lower estimate, with the trace
in place of $1+B^2$, applies to every direction orthogonal to the mean.
This compares the chosen axis with the infimum over all unit readouts.
-/

noncomputable section
namespace Squeezing.Mixed

open ChainOperators Exchange GuardHilbert Conjecture OAT CollectiveTraces

variable {n N : ℕ} {w : Config (n+2) → ℝ} {p μ q : ℝ}

def upper (n : ℕ) (p μ : ℝ) :=
  determinant n p μ / ((1+shear n p μ^2)*polarization n p μ^2)

def lower (n : ℕ) (p μ : ℝ) :=
  determinant n p μ / ((2+excess n p μ)*polarization n p μ^2)

def cost (ρ : Op N) := sInf {q | Witness ρ q}

theorem scale_unit (g : ℝ) : unitScale g^2 + (-g*unitScale g)^2 = 1 := by
  rw [unitScale,mul_pow,neg_sq,inv_pow,Real.sq_sqrt (by positivity)]
  field_simp

theorem excess_nonnegative (n : ℕ) (p μ : ℝ) : 0 ≤ excess n p μ := by
  have h : Real.cos (2*μ)^n ≤ 1 := by
    apply (le_abs_self _).trans
    rw [abs_pow]
    exact pow_le_one₀ (abs_nonneg _) (Real.abs_cos_le_one _)
  exact mul_nonneg (by positivity) (div_nonneg (sub_nonneg.mpr h) (by norm_num))

theorem Signs.witness_iff (h : Signs w p) (hP : 0 < polarization n p μ) :
    Witness (mixture w μ) q ↔ ∃ u v : ℝ, u^2+v^2=1 ∧
      (1+excess n p μ)*u^2 + 2*shear n p μ*u*v + v^2 ≤ q * polarization n p μ^2 := by
  have hn : 0 < particles n := by unfold particles; positivity
  have hM : 0 < particles n/2 * polarization n p μ := by positivity
  have hx : 0 < (particles n/2 * polarization n p μ)^2 := sq_pos_of_pos hM
  have ha : ((0:ℝ):ℂ) • jx (n+2) = 0 := by
    rw [Complex.ofReal_zero,zero_smul ℂ (jx _)]
  have he (u v : ℝ) :
      ((n+2:ℕ):ℝ) * noise (mixture w μ) (transverse (n+2) u v) ≤
        q * (particles n/2 * polarization n p μ)^2 ↔
        (1+excess n p μ)*u^2 + 2*shear n p μ*u*v + v^2 ≤ q * polarization n p μ^2 := by
    rw [h.covariance,show ((n+2:ℕ):ℝ) = particles n by simp [particles]]
    have hp : 0 < particles n^2/4 := by positivity
    conv_rhs => rw [←mul_le_mul_iff_right₀ hp]
    ring_nf
  simp only [Witness,h.mean_x,mean_y,mean_z,mul_zero,zero_pow (by decide : 2 ≠ 0),
    add_zero,hx,true_and]
  constructor
  · rintro ⟨a,u,v,hunit,ho,hcost⟩
    have hz := (mul_eq_zero.mp ho).resolve_right hM.ne'
    subst a
    rw [ha,zero_add] at hcost
    exact ⟨u,v,by simpa using hunit,(he u v).mp hcost⟩
  · rintro ⟨u,v,hunit,hcost⟩
    exact ⟨0,u,v,by simpa using hunit,zero_mul _,by rw [ha,zero_add]; exact (he u v).mpr hcost⟩

theorem axis_value (A g : ℝ) :
    (1+A)*unitScale g^2 + 2*g*unitScale g*(-g*unitScale g) + (-g*unitScale g)^2 =
      (1+A-g^2)/(1+g^2) := by
  rw [unitScale]
  field_simp
  ring_nf
  rw [Real.sq_sqrt (by positivity)]
  ring

/-- The same physical spin axis attains this value before any averaging
over the polarization signs could be performed by a detector. -/
theorem Signs.axis (h : Signs w p) :
    let g := shear n p μ
    noise (mixture w μ) (transverse (n+2) (unitScale g) (-g*unitScale g)) =
      particles n/4 * (determinant n p μ/(1+g^2)) := by
  dsimp only
  rw [h.covariance,determinant,axis_value]

theorem Signs.trial (h : Signs w p) (hP : 0 < polarization n p μ) :
    Witness (mixture w μ) (upper n p μ) := by
  rw [h.witness_iff hP]
  let g := shear n p μ
  refine ⟨unitScale g,-g*unitScale g,scale_unit g,le_of_eq ?_⟩
  change (1 + excess n p μ)*unitScale g^2 + 2*g*unitScale g*(-g*unitScale g) +
    (-g*unitScale g)^2 = (1+excess n p μ-g^2)/((1+g^2)*polarization n p μ^2)*_
  rw [axis_value]
  field_simp

theorem Signs.obstruction (h : Signs w p) (hP : 0 < polarization n p μ)
    (hw : Witness (mixture w μ) q) : lower n p μ ≤ q := by
  obtain ⟨u,v,hu,hq⟩ := (h.witness_iff hP).mp hw
  have hA := excess_nonnegative n p μ
  rw [lower,div_le_iff₀ (by positivity),determinant]
  have ht := mul_le_mul_of_nonneg_left hq (by positivity : 0 ≤ 2+excess n p μ)
  linear_combination ht + sq_nonneg ((1+excess n p μ)*u+shear n p μ*v) +
    sq_nonneg (shear n p μ*u+v) - (1+excess n p μ-shear n p μ^2)*hu

theorem Signs.bounds (h : Signs w p) (hP : 0 < polarization n p μ) :
    lower n p μ ≤ cost (mixture w μ) ∧ cost (mixture w μ) ≤ upper n p μ := by
  have hl : ∀ q ∈ {q | Witness (mixture w μ) q}, lower n p μ ≤ q :=
    fun _ hq => h.obstruction hP hq
  exact ⟨le_csInf ⟨_,h.trial hP⟩ hl,csInf_le ⟨_,hl⟩ (h.trial hP)⟩

end Squeezing.Mixed
