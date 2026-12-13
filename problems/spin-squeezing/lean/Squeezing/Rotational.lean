module

public import Squeezing.AxialProfile
public import Squeezing.Frozen
public import Squeezing.GibbsSymmetry

@[expose] public section

/-!
# A rotationally invariant Hamiltonian with a charge-dependent energy

Only invariance under uniform spin rotations is imposed on K. It need
not be a sum of exchange interactions or be spatially homogeneous. The
collective spin measurements agree with those for the axial energy
alone on every input, even when K has a large spectrum of its own.
-/

noncomputable section
namespace Squeezing
open ChainOperators Exchange HybridCasimir HybridQuench Conjecture GuardHilbert Axial
open scoped InnerProductSpace

structure Rotational {N : ℕ} (K : Op N) : Prop where
  symmetric : K.toLinearMap.IsSymmetric
  x : Commute K (jx N)
  y : Commute K (jy N)
  z : Commute K (jz N)

namespace Rotational

variable {N : ℕ} {K : Op N}

theorem exchange {Edge : Type*} [Fintype Edge] (l r : Edge → Fin N) (J : Edge → ℝ) :
    Rotational (HybridQuench.exchange l r J) := by
  refine ⟨exchange_hermitian _ _ _,exchange_commutes _ _ _ _ (jx_invariant N),
    exchange_commutes _ _ _ _ (transverse_invariant N 1 0),?_⟩
  rw [←PathQuench.transverse_z]
  exact exchange_commutes _ _ _ _ (transverse_invariant N 0 1)

theorem add {L : Op N} (h : Rotational K) (g : Rotational L) : Rotational (K+L) := by
  refine ⟨?_,h.x.add_left g.x,h.y.add_left g.y,h.z.add_left g.z⟩
  intro a b
  change ⟪K a+L a,b⟫_ℂ = ⟪a,K b+L b⟫_ℂ
  rw [inner_add_left,inner_add_right]
  exact congrArg₂ (·+·) (h.symmetric a b) (g.symmetric a b)

theorem scalar (h : Rotational K) (a : ℝ) : Rotational ((a:ℂ) • K) := by
  refine ⟨?_,commute_scalar h.x _,commute_scalar h.y _,commute_scalar h.z _⟩
  intro u v
  change ⟪(a:ℂ) • K u,v⟫_ℂ = ⟪u,(a:ℂ) • K v⟫_ℂ
  rw [inner_smul_left,inner_smul_right,Complex.conj_ofReal]
  exact congrArg ((a:ℂ)*·) (h.symmetric u v)

theorem total_spin (N : ℕ) : Rotational (casimir N) := by
  obtain ⟨h₁,h₂,h₃⟩ := spin_algebra N
  obtain ⟨hx,hy,hz⟩ := Protection.spin_casimir _ _ _ h₁ h₂ h₃
  exact ⟨casimir_hermitian N,hx,hy,hz⟩

theorem axis (h : Rotational K) (u v w : ℝ) : Commute K (FieldRotation.spin u v w) := by
  rw [FieldRotation.spin,transverse_split]
  exact (commute_scalar h.x.symm _).symm.add_right
    ((commute_scalar h.y.symm _).symm.add_right (commute_scalar h.z.symm _).symm)

/-- Conservation of the charge implies conservation of any real function
of its eigenvalue. -/
theorem commute_profile {A : Op N} (hc : Commute A (jz N)) (F : ℝ → ℝ) :
    Commute A (profile N F) := by
  let b := EuclideanSpace.basisFun (Config N) ℂ
  have hz (i : Config N) : jz N (b i) = ((SpinBath.bathCharge i / 2 : ℝ):ℂ) • b i := by
    apply PiLp.ext; intro x
    change (∑ k,Exchange.z x k) * b i x = ((SpinBath.bathCharge i / 2 : ℝ):ℂ) * b i x
    rw [ChainPhase.z_sum]
    by_cases he : x=i
    · subst x; push_cast; rfl
    · simp [b,EuclideanSpace.basisFun_apply,he]
  have hd i : jz N (A (b i)) = ((SpinBath.bathCharge i / 2 : ℝ):ℂ) • A (b i) := by
    have hh : jz N (A (b i)) = A (jz N (b i)) := congrArg (fun B : Op N => B (b i)) hc.symm.eq
    rw [hh,hz,map_smul]
  apply ContinuousLinearMap.ext; intro v
  change A (profile N F v) = profile N F (A v)
  rw [←b.sum_repr v]
  simp only [map_sum,map_smul,profile_eigen F (hz _),profile_eigen F (hd _)]

theorem moments (h : Rotational K) (A : Op N) (hc : Commute K A)
    (ψ : Space N) (t u v w : ℝ) :
    let B := FieldRotation.spin (N:=N) u v w
    expval B (Protection.schrodinger (K+A) t ψ) = expval B (Protection.schrodinger A t ψ) ∧
    variance B (Protection.schrodinger (K+A) t ψ) = variance B (Protection.schrodinger A t ψ) := by
  let B := FieldRotation.spin (N:=N) u v w
  have hb := h.axis u v w
  have ha : expval B (Protection.schrodinger (K+A) t ψ) =
      expval B (Protection.schrodinger A t ψ) :=
    Protection.extra_commuting_hamiltonian K A B h.symmetric hc hb ψ t
  have hd : expval (B.comp B) (Protection.schrodinger (K+A) t ψ) =
      expval (B.comp B) (Protection.schrodinger A t ψ) :=
    Protection.extra_commuting_hamiltonian K A (B.comp B) h.symmetric hc (hb.mul_right hb) ψ t
  exact ⟨ha, congrArg₂ (·-·) hd (congrArg (·^2) ha)⟩

theorem mean_x (h : Rotational K) (A : Op N) (hc : Commute K A) (ψ : Space N) (t : ℝ) :
    expval (jx N) (Protection.schrodinger (K+A) t ψ) =
      expval (jx N) (Protection.schrodinger A t ψ) :=
  Protection.extra_commuting_hamiltonian K A _ h.symmetric hc h.x ψ t

theorem witness (h : Rotational K) (A : Op N) (hc : Commute K A) (ψ : Space N) (t q : ℝ) :
    squeezeWitness (Protection.schrodinger (K+A) t ψ) q ↔
      squeezeWitness (Protection.schrodinger A t ψ) q := by
  have hm := h.moments A hc ψ t
  exact ⟨HybridWitness.witness_of_moments (fun u v w =>
    ⟨(hm u v w).1.symm,(hm u v w).2.symm⟩),HybridWitness.witness_of_moments hm⟩

end Rotational
end Squeezing
