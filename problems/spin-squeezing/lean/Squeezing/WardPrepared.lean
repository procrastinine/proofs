module

public import Squeezing.WardGibbsRoot
public import Squeezing.MixedNoiseDensity

@[expose] public section

/-!
# Root mean square in a prepared spin ensemble

No invertibility is required. Every positive operator gives a seminorm
by multiplying the observable on the right by a square root and taking
the Hilbert–Schmidt norm. Unit trace is used for the operator norm bound.
-/

noncomputable section
namespace Squeezing.Ward
open ChainOperators GuardHilbert HybridGibbs GibbsSymmetry TowerIdentity Conjecture
  Mixed MixedNoise
open scoped InnerProductSpace

variable {N : ℕ} {σ H Q A B : Op N} {β : ℝ}

def prepared (σ A : Op N) := Real.sqrt (mean σ (star A*A))

theorem prepared_nonneg : 0 ≤ prepared σ A := Real.sqrt_nonneg _

theorem prepared_sq (h : 0 ≤ σ) : prepared σ A ^ 2 = mean σ (star A*A) :=
  Real.sq_sqrt (mean_star_mul_nonneg h _)

theorem prepared_one (ht : basisTrace σ = 1) : prepared σ 1 = 1 := by
  rw [prepared,star_one,mul_one,mean_one ht,Real.sqrt_one]

theorem prepared_factor (h : 0 ≤ σ) :
    ∃ V : Op N, σ = V * star V ∧ ∀ A, prepared σ A = hs (A*V) := by
  have hp := ContinuousLinearMap.nonneg_iff_isPositive.mp h
  obtain ⟨b,p,hb⟩ := eigenbasis _ hp.isSymmetric
  let V := Velocity.spectral b (fun i => Real.sqrt (p i))
  have hv : star V = V := by
    apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
    exact fun u v => (Velocity.spectral_move _ _ u v).symm
  have he : σ = V*star V := by
    rw [hv]
    apply Velocity.on_basis b
    intro i
    have hi : 0 ≤ p i := by
      rw [←level_expval σ (b i) (p i) (b.norm_eq_one i) (hb i)]
      exact hp.re_inner_nonneg_right _
    unfold V
    rw [mul_apply_eq_comp,hb,Velocity.spectral_level,map_smul,Velocity.spectral_level,
      smul_smul,←sq,←Complex.ofReal_pow,Real.sq_sqrt hi]
  refine ⟨V,he,fun A => ?_⟩
  rw [prepared,mean,hs,he,mul_assoc,cyclic,star_mul]
  simp only [mul_assoc]

theorem prepared_add (h : 0 ≤ σ) : prepared σ (A+B) ≤ prepared σ A + prepared σ B := by
  obtain ⟨V,_,hv⟩ := prepared_factor h
  rw [hv,hv,hv,add_mul]
  exact hs_add

theorem prepared_sub (h : 0 ≤ σ) : prepared σ (A-B) ≤ prepared σ A + prepared σ B := by
  obtain ⟨V,_,hv⟩ := prepared_factor h
  rw [hv,hv,hv,sub_mul]
  exact hs_sub

theorem prepared_smul (h : 0 ≤ σ) {z : ℂ} : prepared σ (z • A) = ‖z‖ * prepared σ A := by
  obtain ⟨V,_,hv⟩ := prepared_factor h
  rw [hv,hv,scalar_mul,hs_smul]

theorem prepared_mul (h : 0 ≤ σ) : prepared σ (A*B) ≤ ‖A‖ * prepared σ B := by
  obtain ⟨V,_,hv⟩ := prepared_factor h
  rw [hv,hv,mul_assoc]
  exact hs_mul_left

theorem prepared_le_norm (h : 0 ≤ σ) (ht : basisTrace σ = 1) : prepared σ A ≤ ‖A‖ := by
  simpa only [mul_one,prepared_one ht] using prepared_mul (A:=A) (B:=1) h

theorem prepared_fixed (ha : ∀ T, Commute Q T → mean σ T = gibbs H T β)
    (hc : Commute Q (star A*A)) : prepared σ A = thermal H A β := by
  rw [prepared,ha _ hc,thermal]

end Squeezing.Ward
