module

public import Squeezing.AxialThermal

@[expose] public section

/-!
# Thermal order with no quadratic curvature

The potential $m^4/N^3$ has vanishing quadratic part at zero. Its
thermal charge width can nevertheless be bounded on the scale $N^{3/4}$.
Write $x=m^2/N^{3/2}$. For any positive $u$, a confining upper bound
on $x^2$ is $ux + (x-u/2)_+^2$. The change in energy is at most $u^2/4$
uniformly over all volumes and all charge sectors.
-/

noncomputable section
namespace Squeezing.Axial

open ChainOperators Exchange HybridCasimir HybridQuench HybridGibbs Conjecture

theorem quadratic_envelope (x u : ℝ) (hx : 0 ≤ x) :
    x^2 ≤ u*x + (max 0 (x-u/2))^2 ∧
      u*x + (max 0 (x-u/2))^2 ≤ x^2 + u^2/4 := by
  rcases le_total 0 (x-u/2) with h|h
  · rw [max_eq_right h]
    constructor <;> nlinarith [sq_nonneg u]
  · rw [max_eq_left h]
    constructor <;> nlinarith [sq_nonneg (x-u/2),mul_nonpos_of_nonneg_of_nonpos hx h]

theorem confining_envelope (a u : ℝ) (ha : 0 ≤ a) :
    Confining (fun m => u*(a*m^2) + (max 0 (a*m^2-u/2))^2) (u*a) := by
  have h : MonotoneOn (fun x : ℝ => (max 0 (a*x-u/2))^2) (Set.Ici 0) := by
    intro x _ y _ hxy
    exact pow_le_pow_left₀ (le_max_left _ _)
      (max_le_max le_rfl (sub_le_sub (mul_le_mul_of_nonneg_left hxy ha) le_rfl)) 2
  have h₁ := (Confining.quadratic (u*a)).add (Confining.monotone h)
  simpa only [add_zero,mul_assoc] using h₁

variable {N : ℕ}

/-- The parameter $u$ permits the confining envelope to be chosen
according to the temperature. -/
theorem quartic_bound_scaled (K : Op N) (hk : K.toLinearMap.IsSymmetric)
    (hx : Commute K (jx N)) (hy : Commute K (transverse N 1 0))
    (hz : Commute K (jz N)) (a β u : ℝ)
    (ha : 0 < a) (hβ : 0 < β) (hu : 0 < u) :
    gibbs (K + profile N (fun m => (a*m^2)^2)) ((jz N)^2) β ≤
      Real.exp (β*(u^2/4)) * (1/(2*(β*(u*a)))+1/4) :=
  perturbed_bound K hk hx hy hz _ _ _ β _ (mul_pos hu ha) hβ
    (confining_envelope a u ha.le) (fun m => quadratic_envelope _ _ (by positivity))

/-- A volume-explicit form of the quartic estimate, uniform over the
isotropic Hamiltonian. -/
theorem quartic_bound (hN : 0 < N) (K : Op N) (hk : K.toLinearMap.IsSymmetric)
    (hx : Commute K (jx N)) (hy : Commute K (transverse N 1 0))
    (hz : Commute K (jz N)) (β : ℝ) (hβ : 0 < β) :
    gibbs (K + profile N (fun m => m^4 / (N:ℝ)^3)) ((jz N)^2) β ≤
      Real.exp (β/4) * ((N:ℝ)*Real.sqrt N/(2*β)+1/4) := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast hN
  have he : (fun m : ℝ => m^4 / (N:ℝ)^3) =
      (fun m : ℝ => (1/((N:ℝ)*Real.sqrt N)*m^2)^2) := by
    funext m
    rw [mul_pow,div_pow,mul_pow,Real.sq_sqrt hn.le]
    ring
  rw [he]
  apply (quartic_bound_scaled K hk hx hy hz _ β 1 (by positivity) hβ one_pos).trans
  apply le_of_eq
  congr 2
  · congr 1
    ring
  · field_simp

end Squeezing.Axial
