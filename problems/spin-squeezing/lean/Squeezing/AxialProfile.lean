module

public import Squeezing.HybridCasimir

@[expose] public section

/-!
# Functions of the collective axial charge

The charge is diagonal in the computational basis. A real function of its
eigenvalue specifies both an axial term in the Hamiltonian and an observable
whose Gibbs expectation measures a fluctuation.
-/

noncomputable section
namespace Squeezing.Axial

open ChainOperators Exchange HybridCasimir HybridQuench
open scoped InnerProductSpace

/-- Moving away from the centre costs at least the corresponding increase
in $a m^2$ on every unit charge step. A step across the centre between
$-1/2$ and $1/2$ imposes no restriction. -/
def Confining (F : ℝ → ℝ) (a : ℝ) : Prop :=
  ∀ m : ℝ, 0 ≤ (2*m+1) * (F (m+1) - F m - a*(2*m+1))

theorem Confining.quadratic (a : ℝ) : Confining (fun m => a*m^2) a := by
  intro m
  apply le_of_eq
  ring

theorem Confining.add {F G : ℝ → ℝ} {a b : ℝ} (hf : Confining F a) (hg : Confining G b) :
    Confining (fun m => F m + G m) (a+b) := by
  intro m
  linear_combination hf m + hg m

/-- An even perturbation increasing with the charge squared is confining
relative to zero. -/
theorem Confining.monotone {f : ℝ → ℝ} (hf : MonotoneOn f (Set.Ici 0)) :
    Confining (fun m => f (m^2)) 0 := by
  intro m
  simp only [zero_mul,sub_zero]
  rcases le_total 0 (2*m+1) with h|h
  · exact mul_nonneg h (sub_nonneg.mpr
      (hf (sq_nonneg _) (sq_nonneg _) (by nlinarith)))
  · exact mul_nonneg_of_nonpos_of_nonpos h (sub_nonpos.mpr
      (hf (sq_nonneg _) (sq_nonneg _) (by nlinarith)))

theorem Confining.quartic {a : ℝ} (ha : 0 ≤ a) :
    Confining (fun m => a*m^4) 0 := by
  intro m
  simpa only [←pow_mul,show 2*2 = (4:ℕ) by rfl] using
    (Confining.monotone (f := fun x => a*x^2)
      (fun _ hx _ _ h => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx h 2) ha) m)

/-- The operator $F(J_z)$ in the computational basis, with spin eigenvalues
$\pm 1/2$ at each site. -/
def profile (N : ℕ) (F : ℝ → ℝ) : Op N :=
  diagonal (fun x => (F (SpinBath.bathCharge x / 2) : ℂ))

variable {N : ℕ}

@[simp] theorem profile_apply (F : ℝ → ℝ) (v : Space N) (x : Config N) :
    profile N F v x = (F (SpinBath.bathCharge x / 2) : ℂ) * v x := rfl

theorem profile_symmetric (N : ℕ) (F : ℝ → ℝ) :
    (profile N F).toLinearMap.IsSymmetric := by
  intro u v
  exact diagonal_symmetric _ (fun x => by simp) u v

theorem profile_eigen (F : ℝ → ℝ) {v : Space N} {m : ℝ} (h : jz N v = (m:ℂ) • v) :
    profile N F v = (F m : ℂ) • v := by
  apply PiLp.ext
  intro x
  change (F (SpinBath.bathCharge x / 2) : ℂ) * v x = (F m:ℂ)*v x
  by_cases hv : v x = 0
  · simp [hv]
  have he : (∑ i,z x i) * v x = (m:ℂ) * v x :=
    congrArg (fun u : Space N => u x) h
  rw [ChainPhase.z_sum] at he
  have hm : SpinBath.bathCharge x / 2 = m := by
    apply Complex.ofReal_injective
    push_cast
    exact mul_right_cancel₀ hv he
  rw [hm]

theorem profile_charge (N : ℕ) (F : ℝ → ℝ) : Commute (profile N F) (jz N) := by
  apply ContinuousLinearMap.ext
  intro v
  apply PiLp.ext
  intro x
  change (F (SpinBath.bathCharge x / 2):ℂ) * ((∑ i,z x i) * v x) =
    (∑ i,z x i) * ((F (SpinBath.bathCharge x / 2):ℂ) * v x)
  ring

theorem profile_add (N : ℕ) (F G : ℝ → ℝ) :
    profile N (fun m => F m + G m) = profile N F + profile N G := by
  apply ContinuousLinearMap.ext
  intro v
  apply PiLp.ext
  intro x
  simp only [profile_apply,add_apply,PiLp.add_apply,Complex.ofReal_add,add_mul]

theorem profile_quadratic (N : ℕ) (a : ℝ) :
    profile N (fun m => a*m^2) = (a:ℂ) • (jz N)^2 := by
  apply ContinuousLinearMap.ext
  intro v
  apply PiLp.ext
  intro x
  change ((a*(SpinBath.bathCharge x / 2)^2:ℝ):ℂ) * v x =
    (a:ℂ) * ((∑ i,z x i) * ((∑ i,z x i) * v x))
  rw [ChainPhase.z_sum]
  push_cast
  ring

end Squeezing.Axial
