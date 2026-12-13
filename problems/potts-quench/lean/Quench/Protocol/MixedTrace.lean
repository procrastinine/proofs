module

public import Quench.Protocol.HeatedEvolution

/-!
# Real boundary of the fractional trace

In two eigenbases a fractional product of the two densities
gives exactly the mixed thermal reading. The chronological
product on the real boundary is the signed pulse train.
-/

@[expose] public section
noncomputable section

open Filter Set Topology Complex

namespace Quench.Protocol

open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {ρ σ : Density H}

theorem State.Faithful.mixed_trace (hσ : σ.Faithful) (hρ : ρ.Faithful)
    (V : H ≃ₗᵢ[ℂ] H) (e : ℝ) :
    LinearMap.trace ℂ H (σ.heat (1-e) * ρ.heat e * V.toLinearEquiv.toLinearMap) =
      σ.mixedEcho ρ V e := by
  rw [LinearMap.trace_eq_sum_inner _ σ.basis,State.mixedEcho]
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_apply_eq_comp,mul_apply_eq_comp,State.heat,State.heat,
    spectralMap_coordinate,spectralMap_inner,Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Real.rpow_def_of_pos (hσ j),Real.rpow_def_of_pos (hρ k),ofReal_mul,
    ofReal_exp,ofReal_exp,ofReal_mul,ofReal_mul,ofReal_sub,ofReal_one]
  simp only [LinearEquiv.coe_coe,LinearIsometryEquiv.coe_toLinearEquiv]
  ring

variable [FiniteDimensional ℂ H] {κ : Type*} [Fintype κ] {n : ℕ}
    {X : κ → H →ₗ[ℂ] H} (hX : ∀ j, (X j).IsSymmetric)
    (c : ℕ → κ → ℝ) (t : ℕ → ℝ)

def times (t : ℕ → ℝ) (n : ℕ) : Fin n → ℝ := fun j => t (j.val+1)

def extendTimes (u : Fin n → ℝ) (i : ℕ) := if h : i-1 < n then u ⟨i-1,h⟩ else 0

theorem times_extend (u : Fin n → ℝ) : times (extendTimes u) n = u := by
  ext i
  simp [times,extendTimes]

theorem elapsed_times (t : ℕ → ℝ) (n : ℕ) : ∑ i, times t n i = elapsed t n := by
  rw [elapsed,← Fin.sum_univ_eq_sum_range]
  rfl

def pulseProduct (ρ : Density H) (hX : ∀ j, (X j).IsSymmetric)
    (c : ℕ → κ → ℝ) (z : Fin n → ℂ) :=
  chronology (fun i => heatedEvolution ρ (field_symmetric hX (c (i.val+1))) (I*z i))

theorem pulseProduct_real (ρ : Density H) (x : H) (n : ℕ) :
    pulseProduct ρ hX c (actual (times t n)) x = trainUnitary ρ hX c t n x := by
  induction n with
  | zero => rw [pulseProduct,chronology_empty,trainUnitary]; rfl
  | succ n ih =>
    rw [pulseProduct,chronology_last,mul_apply_eq_comp,trainUnitary]
    change heatedEvolution ρ (field_symmetric hX (c (n+1))) (I*(t (n+1):ℂ))
        (pulseProduct ρ hX c (actual (times t n)) x) = _
    rw [ih,heatedEvolution_real]; rfl

def fractionalTrace (ρ σ : Density H) (hX : ∀ j, (X j).IsSymmetric)
    (c : ℕ → κ → ℝ) (e : ℝ) (z : Fin n → ℂ) :=
  LinearMap.trace ℂ H (σ.heat (1-e) * ρ.heat (e - I*(∑ i, z i)) * pulseProduct ρ hX c z)

theorem fractionalTrace_real (hσ : σ.Faithful) (hρ : ρ.Faithful) (e : ℝ) (n : ℕ) :
    fractionalTrace ρ σ hX c e (actual (times t n)) =
      σ.mixedEcho ρ (echoUnitary ρ hX c t n) e := by
  have he : (∑ i, actual (times t n) i) = (elapsed t n:ℂ) := by
    rw [← elapsed_times,ofReal_sum]; rfl
  rw [fractionalTrace,← hσ.mixed_trace hρ,he,sub_eq_add_neg (e:ℂ),← neg_mul,ρ.heat_add]
  apply congrArg (LinearMap.trace ℂ H)
  ext x
  simp only [mul_apply_eq_comp,pulseProduct_real,echoUnitary,LinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toLinearEquiv,LinearIsometryEquiv.trans_apply,inverse_free_evolution]

end Quench.Protocol
end
