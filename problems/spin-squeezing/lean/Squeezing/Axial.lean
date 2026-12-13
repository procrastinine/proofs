module

public import Squeezing.AxialLadder
public import Squeezing.HybridGibbs

@[expose] public section

/-!
# Axial Gibbs fluctuations on the qubit space

For the Hamiltonian $K+aQ^2$ with $a>0$ and a rotationally invariant
operator $K$, the axial second moment is at most $1/(2\beta a)+1/4$.
Both the trace and the Hamiltonian act on the full space of qubits.
In particular the isotropic exchange graph may have either sign.
-/

noncomputable section
namespace Squeezing.Axial

open ChainOperators Exchange HybridCasimir HybridQuench HybridGibbs Conjecture
open scoped InnerProductSpace

variable {N : ℕ}

/-- For an arbitrary finite ladder on the qubit space the axial bound
refers to the computational Gibbs trace. -/
theorem gibbs_bound_of_ladder {Q R D K : Op N} (l : Ladder Q R D)
    (hk : K.toLinearMap.IsSymmetric) (hkq : Commute K Q) (hkr : Commute K R)
    (a β : ℝ) (ha : 0 < a) (hβ : 0 < β) :
    gibbs (K + (a:ℂ) • Q^2) (Q^2) β ≤ 1/(2*(β*a)) + 1/4 := by
  have hd : Module.finrank ℂ (Space N) = 2^N := by
    simp [Space,finrank_euclideanSpace,Config]
  let : NeZero (2^N) := ⟨by positivity⟩
  obtain ⟨B,F,m,hF,hm,h⟩ := l.spectral_bound hd hk hkq hkr a β ha hβ
  have hq (i : Fin (2^N)) : GuardHilbert.expval (Q^2) (B i) = m i ^ 2 := by
    apply level_expval _ _ _ (B.norm_eq_one i)
    change Q (Q (B i)) = _
    rw [hm,map_smul,hm,smul_smul,Complex.ofReal_pow,pow_two]
  rw [gibbs_diagonal _ _ β B F hF]
  simp_rw [hq]
  exact h

theorem spin_ladder (N : ℕ) :
    Ladder (jz N) (jx N + Complex.I • transverse N 1 0)
      (jx N - Complex.I • transverse N 1 0) := by
  obtain ⟨hxy,hyz,hzx⟩ := spin_algebra N
  have hz : (jz N).toLinearMap.IsSymmetric := by
    rw [←PathQuench.transverse_z]
    exact transverse_symmetric 0 1
  exact Ladder.of_spin _ _ _ jx_symmetric (transverse_symmetric 1 0) hz hxy hyz hzx

/-- No locality or sign assumption on the isotropic Hamiltonian $K$ is
needed. The anisotropy coefficient $a$ may depend on the volume. -/
theorem gibbs_bound_isotropic (K : Op N) (hk : K.toLinearMap.IsSymmetric)
    (hx : Commute K (jx N)) (hy : Commute K (transverse N 1 0))
    (hz : Commute K (jz N)) (a β : ℝ) (ha : 0 < a) (hβ : 0 < β) :
    gibbs (K + (a:ℂ) • (jz N)^2) ((jz N)^2) β ≤ 1/(2*(β*a)) + 1/4 :=
  gibbs_bound_of_ladder (spin_ladder N) hk hz (hx.add_right (commute_scalar hy.symm _).symm) a β ha hβ

/-- The actual graph Hamiltonian has an extensive axial second moment
at positive temperature, uniformly over all signed edge weights. -/
theorem gibbs_bound {Edge : Type*} [Fintype Edge] (hN : 0 < N)
    (l r : Edge → Fin N) (J : Edge → ℝ) (κ β : ℝ) (hκ : 0 < κ) (hβ : 0 < β) :
    gibbs (HybridQuench.exchange l r J + xy N κ) ((jz N)^2) β ≤
      (N:ℝ)/(2*(β*κ)) + 1/4 := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast hN
  let K := HybridQuench.exchange l r J + ((-κ/(N:ℝ):ℝ):ℂ) • casimir N
  have hk : K.toLinearMap.IsSymmetric := by
    intro u v
    change ⟪K u,v⟫_ℂ = ⟪u,K v⟫_ℂ
    simp only [K,add_apply,smul_apply,inner_add_left,inner_add_right,
      inner_smul_left,inner_smul_right,Complex.conj_ofReal,exchange_hermitian,
      casimir_hermitian]
  obtain ⟨h₁,h₂,h₃⟩ := spin_algebra N
  obtain ⟨hcx,hcy,hcz⟩ := Protection.spin_casimir _ _ _ h₁ h₂ h₃
  have hconst (A : Op N) (hi : SpatiallyInvariant A) (hc : Commute (casimir N) A) :
      Commute K A :=
    (exchange_commutes l r J _ hi).add_left (commute_scalar hc _)
  have hzi : SpatiallyInvariant (jz N) := by
    rw [←PathQuench.transverse_z]
    exact transverse_invariant N 0 1
  have h := gibbs_bound_isotropic K hk (hconst _ (jx_invariant N) hcx)
    (hconst _ (transverse_invariant N 1 0) hcy) (hconst _ hzi hcz)
    (κ/N) β (div_pos hκ hn) hβ
  rw [xy_split,←add_assoc]
  apply h.trans
  apply le_of_eq
  field_simp

end Squeezing.Axial
