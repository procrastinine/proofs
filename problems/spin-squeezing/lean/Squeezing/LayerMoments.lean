module

public import Squeezing.LayerRotation

@[expose] public section

/-!
# Interpolation of measured moments

The hidden spins contribute an isotropic term to the normalized variance.
The remaining weight multiplies the covariance form of a single layer
twisted with the same phase on all measured and hidden sites.
-/

noncomputable section
namespace Squeezing.Layer

open ChainOperators Exchange Mixed SpinBath OAT

variable {n M : ℕ} {p x q : ℝ}

def observed (n M : ℕ) (p x : ℝ) := phaseAverage M x (state (n+2) p x)

def loss (n M : ℕ) : ℝ := (M:ℝ)/((n:ℝ)+M+1)

def retained (n M : ℕ) : ℝ := ((n:ℝ)+1)/((n:ℝ)+M+1)

def form (n : ℕ) (p x u v : ℝ) :=
  (1+Mixed.excess n p x)*u^2 + 2*Mixed.shear n p x*u*v+v^2

theorem weights (n M : ℕ) : loss n M + retained n M = 1 := by
  unfold loss retained
  field_simp
  ring

theorem loss_nonnegative (n M : ℕ) : 0 ≤ loss n M := by unfold loss; positivity

theorem retained_positive (n M : ℕ) : 0 < retained n M := by unfold retained; positivity

theorem mean_x (n M : ℕ) (hp : 0 ≤ p) (hp' : p ≤ 1) (x : ℝ) :
    mean (observed n M p x) (jx (n+2)) = particles n/2 * polarization (n+M) p x := by
  rw [observed,state,phaseAverage,Layer.mixture_mean]
  simp_rw [MixedNoise.rotated_x,(signs (n+2) hp hp').mean_x]
  rw [average_scale',cosine_average,polarization,polarization,
    show n+M+1=n+1+M by omega,pow_add]
  ring

theorem mean_plane (n M : ℕ) (p x u v : ℝ) :
    mean (observed n M p x) (transverse (n+2) u v) = 0 := by
  have h := pair_mean M x (Mixed.mixture (law p) x) (transverse (n+2) u v)
  simp_rw [MixedNoise.rotated_plane,average_const (law_total _ _)] at h
  rw [observed,state]
  linarith only [h]

theorem raw (n M : ℕ) (hp : 0 ≤ p) (hp' : p ≤ 1) (x u v : ℝ) :
    mean (observed n M p x) ((transverse (n+2) u v)^2) =
      particles n/4*(u^2+v^2+((n:ℝ)+1)*p^2*u^2/2*(1-Real.cos (2*x)^(n+M)) +
      2*((n:ℝ)+1)*p*Real.sin x*Real.cos x^(n+M)*u*v) := by
  have he := pair_mean M x (Mixed.mixture (law p) x) ((transverse (n+2) u v)^2)
  simp_rw [MixedNoise.rotated_square (signs (n+2) hp hp')] at he
  let A := ((n:ℝ)+1)*p^2*u^2/2
  have ht (θ : ℝ) :
      u^2+v^2+A*(1-Real.cos (2*θ)*Real.cos (2*x)^n)+2*Mixed.shear n p x*u*v*Real.cos θ =
      (u^2+v^2+A) + (2*Mixed.shear n p x*u*v)*Real.cos θ +
      (-A*Real.cos (2*x)^n)*Real.cos (2*θ) := by ring
  unfold A at ht
  simp_rw [ht] at he
  rw [average_scale,trig_average,Mixed.shear] at he
  rw [observed,state,pow_add,pow_add]
  linear_combination he/2

theorem interpolation (n M : ℕ) (hp : 0 ≤ p) (hp' : p ≤ 1) (x u v : ℝ) :
    4/((n+2:ℕ):ℝ) * mean (observed n M p x) ((transverse (n+2) u v)^2) =
      loss n M*(u^2+v^2)+retained n M*form (n+M) p x u v := by
  rw [raw n M hp hp',particles,loss,retained,form,excess,shear]
  push_cast
  field_simp
  ring

theorem polarization_eq (n M : ℕ) (hp : 0 ≤ p) (hp' : p ≤ 1) (x : ℝ) :
    MixedNoise.magnetization (observed n M p x) = polarization (n+M) p x := by
  rw [MixedNoise.magnetization,mean_x n M hp hp',particles]
  push_cast
  field_simp

theorem observed_z (n M : ℕ) (hp : 0 ≤ p) (hp' : p ≤ 1) (x : ℝ) :
    MixedNoise.secondZ (observed n M p x) = 1 := by
  rw [MixedNoise.secondZ,←PathQuench.transverse_z,interpolation n M hp hp',form]
  simpa using weights n M

theorem witness_iff (hp : 0 ≤ p) (hp' : p ≤ 1) :
    Witness (observed n M p x) q ↔ polarization (n+M) p x ≠ 0 ∧
      ∃ u v : ℝ, u^2+v^2=1 ∧ loss n M+retained n M*form (n+M) p x u v ≤
         q*polarization (n+M) p x^2 := by
  have hy : mean (observed n M p x) (Conjecture.jy (n+2)) = 0 := mean_plane _ _ _ _ 1 0
  have hz : mean (observed n M p x) (jz (n+2)) = 0 := by rw [←PathQuench.transverse_z,mean_plane]
  have hz2 := observed_z n M hp hp' x
  rw [MixedNoise.witness_plane (by omega) hy hz hz2,polarization_eq n M hp hp']
  apply and_congr_right
  intro _
  refine exists_congr fun u => exists_congr fun v => and_congr_right fun h => ?_
  have he := MixedNoise.transverse_normalized (observed n M p x) u v
  rw [hz2,one_mul,interpolation n M hp hp',h,mul_one] at he
  rw [he]

end Squeezing.Layer
