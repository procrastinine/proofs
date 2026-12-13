module

public import Squeezing.HybridWitness

@[expose] public section


/-! # Conservation of ordinary spin squeezing under isotropic dynamics

On the full finite qubit Hilbert space, an autonomous Hamiltonian commuting
with the three components of total spin preserves every collective quadrature
mean and variance. This gives an equivalence for each Wineland threshold,
without any assumption on the initial state, the graph, or the temperature.
-/

noncomputable section
namespace Squeezing.Frozen
open ChainOperators GuardHilbert Protection
open scoped InnerProductSpace

private theorem zero_flow {N : ℕ} (t : ℝ) (ψ : Space N) :
    schrodinger (0 : ChainOperators.Op N) t ψ = ψ := by
  have hg : generator (0 : ChainOperators.Op N) = 0 := by
    apply ContinuousLinearMap.ext; intro v
    change (-Complex.I) • (0 : Space N) = 0
    exact smul_zero ..
  simp only [schrodinger,flow,hg,smul_zero,NormedSpace.exp_zero,one_apply_eq_self]

/-- A conserved Hermitian observable is unnecessary here: only the
Hamiltonian needs to be Hermitian. -/
theorem conserved {N : ℕ} (H A : ChainOperators.Op N)
    (hH : ∀ x y, ⟪H x,y⟫_ℂ = ⟪x,H y⟫_ℂ) (hA : Commute H A) (t : ℝ) (ψ : Space N) :
    expval A (schrodinger H t ψ) = expval A ψ := by
  have h := extra_commuting_hamiltonian H 0 A hH (Commute.zero_right H) hA ψ t
  simpa only [add_zero,zero_flow,expval] using! h

theorem moments {N : ℕ} (H : ChainOperators.Op N)
    (hH : ∀ x y, ⟪H x,y⟫_ℂ = ⟪x,H y⟫_ℂ)
    (hx : Commute H (jx N)) (hy : Commute H (Conjecture.jy N)) (hz : Commute H (jz N))
    (t : ℝ) (ψ : Space N) (u v w : ℝ) :
    let A := FieldRotation.spin (N:=N) u v w
    expval A (schrodinger H t ψ) = expval A ψ ∧ variance A (schrodinger H t ψ) = variance A ψ := by
  let A := FieldRotation.spin (N:=N) u v w
  have hc : Commute H A := by
    dsimp only [A,FieldRotation.spin]
    rw [HybridCasimir.transverse_split]
    exact (HybridQuench.commute_scalar hx.symm _).symm.add_right
      ((HybridQuench.commute_scalar hy.symm _).symm.add_right
        (HybridQuench.commute_scalar hz.symm _).symm)
  have h1 := conserved H A hH hc t ψ
  have h2 := conserved H (A.comp A) hH (hc.mul_right hc) t ψ
  exact ⟨h1,by unfold variance; rw [h1,h2]⟩

/-- The optimized Wineland criterion is frozen for every initial state and all
times when the three collective spin components are conserved. -/
theorem witness_iff {N : ℕ} (H : ChainOperators.Op N)
    (hH : ∀ x y, ⟪H x,y⟫_ℂ = ⟪x,H y⟫_ℂ)
    (hx : Commute H (jx N)) (hy : Commute H (Conjecture.jy N)) (hz : Commute H (jz N))
    (t q : ℝ) (ψ : Space N) :
    Conjecture.squeezeWitness (schrodinger H t ψ) q ↔ Conjecture.squeezeWitness ψ q := by
  have hm := moments H hH hx hy hz t ψ
  exact ⟨HybridWitness.witness_of_moments (fun u v w =>
    ⟨(hm u v w).1.symm,(hm u v w).2.symm⟩),HybridWitness.witness_of_moments hm⟩

/-- Any weighted spin-1/2 isotropic Heisenberg exchange, including nearest-
neighbor exchange on finite lattices, satisfies the frozen-witness theorem. -/
theorem exchange_witness_iff {N : ℕ} {Edge : Type*} [Fintype Edge] (l r : Edge → Fin N)
    (J : Edge → ℝ) (t q : ℝ) (ψ : Space N) :
    Conjecture.squeezeWitness (schrodinger (HybridQuench.exchange l r J) t ψ) q ↔
      Conjecture.squeezeWitness ψ q := by
  apply witness_iff _ (HybridQuench.exchange_hermitian l r J)
  · exact HybridQuench.exchange_commutes _ _ _ _ (HybridQuench.jx_invariant N)
  · exact HybridQuench.exchange_commutes _ _ _ _ (HybridQuench.transverse_invariant N 1 0)
  · rw [← PathQuench.transverse_z]
    exact HybridQuench.exchange_commutes _ _ _ _ (HybridQuench.transverse_invariant N 0 1)

end Squeezing.Frozen
