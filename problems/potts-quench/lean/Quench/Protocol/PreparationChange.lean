module

public import Quench.Protocol.Endpoint

/-!
# Changing the preparing fields

At equal thermal fractions the adjoint interchanges the two
preparations. The mixed-echo estimate can therefore be used in
both directions. Subtracting the two Gibbs identities controls
the sum of the two relative entropies directly, without knowing
the change in log partition functions.
-/

@[expose] public section
noncomputable section

open Filter Set Topology Complex

namespace Quench.Protocol

open scoped InnerProductSpace ComplexConjugate

variable {H J : Type*} [Fintype J] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {ρ σ τ : State J H}

theorem State.echo_adjoint (σ : State J H) (U : H ≃ₗᵢ[ℂ] H) :
    conj (σ.echo U.symm) = σ.echo U := by
  simp only [State.echo,map_sum,map_mul,conj_ofReal,inner_conj_symm,U.symm.inner_map_eq_flip,
    LinearIsometryEquiv.symm_symm]

theorem State.mixedEcho_adjoint (σ τ : State J H) (U : H ≃ₗᵢ[ℂ] H) :
    conj (τ.mixedEcho σ U.symm (1/2)) = σ.mixedEcho τ U (1/2) := by
  simp only [State.mixedEcho,map_sum,map_mul,conj_ofReal,inner_conj_symm,U.symm.inner_map_eq_flip,
    LinearIsometryEquiv.symm_symm,show (1:ℝ)-1/2 = 1/2 by norm_num]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by rw [mul_comm (τ.weight _ ^ _)]

theorem State.echo_change (hσ : σ.Faithful) (hτ : τ.Faithful) (U : H ≃ₗᵢ[ℂ] H) :
    ‖σ.echo U - τ.echo U‖ ≤ Real.sqrt (2 * (σ.relative τ + τ.relative σ)) := by
  let A := ‖σ.echo U - σ.mixedEcho τ U (1/2)‖
  let B := ‖σ.mixedEcho τ U (1/2) - τ.echo U‖
  have ha : A^2 ≤ σ.relative τ := by
    unfold A
    rw [norm_sub_rev]
    simpa using State.mixedEcho_change_sq U (by norm_num : (0:ℝ) ≤ 1/2) le_rfl hσ hτ
  have hb : B^2 ≤ τ.relative σ := by
    unfold B
    rw [← σ.mixedEcho_adjoint τ U,← τ.echo_adjoint U,← map_sub,Complex.norm_conj]
    simpa using State.mixedEcho_change_sq U.symm (by norm_num : (0:ℝ) ≤ 1/2) le_rfl hτ hσ
  apply (norm_sub_le_norm_sub_add_norm_sub _ (σ.mixedEcho τ U (1/2)) _).trans
  apply Real.le_sqrt_of_sq_le
  change (A+B)^2 ≤ _
  nlinarith [sq_nonneg (A-B)]

variable {T S : H →ₗ[ℂ] H} {p q : ℝ}

theorem GibbsShift.symmetric_relative (h : GibbsShift ρ σ T (-1) p)
    (g : GibbsShift ρ τ S (-1) q) :
    σ.relative τ + τ.relative σ = (σ.expect S - σ.expect T) + (τ.expect T - τ.expect S) := by
  have hs := g.balance σ
  have ht := h.balance τ
  linarith [h.entropy,g.entropy]

variable {κ : Type*} [Fintype κ] {X : κ → H →ₗ[ℂ] H} {K : κ → ℝ}
    {a d : κ → ℝ} {P b : ℝ}

def initialCap (K : κ → ℝ) (b P : ℝ) :=
  entropyCap b ((∑ j, K j)*P) ((∑ j, K j)*P)

def preparationScale (K : κ → ℝ) (b P : ℝ) :=
  4 * (∑ j, K j) * (1+initialCap K b P)^b

theorem preparation_change (h : SourceBound ρ X K b) (ha : ‖a‖ ≤ P) (hd : ‖d‖ ≤ P)
    (g : GibbsShift ρ σ (field X a) (-1) p) (f : GibbsShift ρ τ (field X d) (-1) q)
    (U : H ≃ₗᵢ[ℂ] H) :
    ‖σ.echo U - τ.echo U‖ ≤ Real.sqrt (preparationScale K b P * ‖a-d‖) := by
  have hs := h.difference σ d a
  rw [norm_sub_rev] at hs
  have hu (ω : State J H) (ho : ω.relative ρ ≤ initialCap K b P) :
      (∑ j, K j)*‖a-d‖*(1+ω.relative ρ)^b ≤ (∑ j, K j)*‖a-d‖*(1+initialCap K b P)^b :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
      (add_nonneg zero_le_one (h.faithful.supported ω).relative_nonneg)
      (add_le_add_right ho _) h.exponent) (mul_nonneg h.total_nonnegative (norm_nonneg _))
  apply (State.echo_change g.faithful f.faithful U).trans (Real.sqrt_le_sqrt ?_)
  rw [g.symmetric_relative f,preparationScale]
  have h₁ := (le_abs_self _).trans (hs.trans (hu σ (h.initial g ha)))
  have h₂ := (le_abs_self _).trans ((h.difference τ a d).trans (hu τ (h.initial f hd)))
  linarith

end Quench.Protocol
end
