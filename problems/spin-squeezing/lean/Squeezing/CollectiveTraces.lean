module

public import Squeezing.SpinTraces
public import Squeezing.GuardHilbert

@[expose] public section


/-! # Collective spin readout on the finite qubit Hilbert space -/
noncomputable section
namespace Squeezing.CollectiveTraces
open OAT ChainOperators SpinTraces Exchange GuardHilbert
open scoped BigOperators InnerProductSpace

def sumLocal (N : ℕ) (A : Bool → Bool → ℂ) : Op N := ∑ i : Fin N, localOp A i

def unitScale (g : ℝ) : ℝ := (Real.sqrt (1+g^2))⁻¹

def axis (n : ℕ) (μ : ℝ) : Op (n+2) :=
  let g := gain n (Real.sin μ)
  transverse (n+2) (unitScale g) (-g*unitScale g)

theorem axis_norm (n : ℕ) (μ : ℝ) : ‖axis n μ‖ ≤ particles n/2 := by
  let g := gain n (Real.sin μ)
  have h : (unitScale g)^2 + (-g*unitScale g)^2 = 1 := by
    rw [unitScale, mul_pow, neg_sq, inv_pow, Real.sq_sqrt (by positivity)]
    field_simp
  simpa [axis, g, particles] using! transverse_norm (n+2) _ _ h

private theorem localOp_bits {N : ℕ} (A : Bool → Bool → ℂ) (i : Fin N)
    (ψ : Space N) (x : Config N) :
    localOp A i ψ x = A (x i) (x i) * ψ x + A (x i) (!(x i)) * (flipUnitary i ψ) x := by
  have he : (flip i).symm x = Function.update x i (!(x i)) := by
    funext j
    by_cases h : j=i <;> simp [ChainOperators.flip, Function.update, h]
  change (∑ b : Bool, A (x i) b * ψ (Function.update x i b)) =
    A (x i) (x i)*ψ x + A (x i) (!(x i)) * ψ ((flip i).symm x)
  rw [he, Fintype.sum_bool]
  have hs := Function.update_eq_self i x
  cases hb : x i
  · rw [hb] at hs
    rw [hs]
    exact add_comm ..
  · rw [hb] at hs
    rw [hs]
    rfl

theorem jx_sumLocal (N : ℕ) : jx N = ((1/2:ℝ):ℂ) • sumLocal N X := by
  have hi (i : Fin N) : sx i = ((1/2:ℝ):ℂ) • localOp X i := by
    ext ψ x
    change (1/2:ℂ) * flipUnitary i ψ x = ((1/2:ℝ):ℂ)*localOp X i ψ x
    rw [localOp_bits]
    cases hb : x i <;> simp [X]
  simp only [jx, hi, sumLocal, Finset.smul_sum]

theorem transverse_sumLocal (N : ℕ) (u g : ℝ) :
    transverse N u (-g*u) = ((u/2:ℝ):ℂ) • sumLocal N (readout g) := by
  have hi (i : Fin N) : transverseSite i u (-g*u) = ((u/2:ℝ):ℂ) • localOp (readout g) i := by
    ext ψ x
    change z x i * (((-g*u:ℝ):ℂ) * ψ x + (-(u:ℂ)*Complex.I) * flipUnitary i ψ x) =
      ((u/2:ℝ):ℂ) * localOp (readout g) i ψ x
    rw [localOp_bits]
    cases hb : x i <;> simp [z,hb,readout,Y,Z,sign] <;> ring
  simp only [transverse,hi,sumLocal,Finset.smul_sum]

theorem expval_rsmul {N : ℕ} (c : ℝ) (S : Op N) (ψ : Space N) :
    expval ((c:ℂ) • S) ψ = c * expval S ψ := by
  change (⟪ψ,(c:ℂ) • S ψ⟫_ℂ).re = _
  rw [inner_smul_right (𝕜:=ℂ), Complex.re_ofReal_mul]; rfl

theorem variance_rsmul {N : ℕ} (c : ℝ) (S : Op N) (ψ : Space N) :
    variance ((c:ℂ) • S) ψ = c^2 * variance S ψ := by
  have hs : (((c:ℂ) • S).comp ((c:ℂ) • S)) = (((c^2:ℝ):ℂ) • S.comp S) := by
    ext1 x
    simp only [ContinuousLinearMap.comp_apply, smul_apply, map_smul,
      smul_smul, sq, Complex.ofReal_mul]
  simp only [variance,hs,expval_rsmul]; ring

/-- Aggregation of all local X expectations, independent of the input state. -/
theorem polar_mean {n : ℕ} (μ : ℝ) (ψ : Space (n+2))
    (h : ∀ i : Fin (n+2), ⟪ψ,localOp X i ψ⟫_ℂ = oneTrace (n+1) μ X) :
    expval (jx (n+2)) ψ = particles n/2 * (oneTrace (n+1) μ X).re := by
  rw [jx_sumLocal,expval_rsmul]
  simp [expval,sumLocal,sum_apply,inner_sum,h,particles]; ring

/-- Summing one- and two-site moments gives the full unnormalized variance.
The same-site square and all ordered distinct-site pairs are both included. -/
theorem variance_sum {n : ℕ} (μ : ℝ) (ψ : Space (n+2))
    (one : ∀ A, ∀ i : Fin (n+2), ⟪ψ,localOp A i ψ⟫_ℂ = oneTrace (n+1) μ A)
    (two : ∀ A B, ∀ i j : Fin (n+2), i≠j →
      ⟪ψ,localOp A i (localOp B j ψ)⟫_ℂ = twoTrace n μ A B) :
    variance (sumLocal (n+2) (readout (gain n (Real.sin μ)))) ψ =
      particles n * collectiveRaw n μ := by
  let g := gain n (Real.sin μ)
  let A := readout (g:ℂ)
  have hm : expval (sumLocal (n+2) A) ψ = particles n * (oneTrace (n+1) μ A).re := by
    simp [expval,sumLocal,sum_apply,inner_sum,one,particles]
  have pair (i j : Fin (n+2)) : (⟪ψ,localOp A i (localOp A j ψ)⟫_ℂ).re =
      (if i=j then (oneTrace (n+1) μ (readoutSq g)).re else (twoTrace n μ A A).re) := by
    split_ifs with he
    · subst j
      rw [same_site]
      exact congrArg Complex.re (one (readoutSq g) i)
    · exact congrArg Complex.re (two A A i j he)
  have hs : expval ((sumLocal (n+2) A).comp (sumLocal (n+2) A)) ψ =
      ∑ i : Fin (n+2), ∑ j : Fin (n+2),
        if i=j then (oneTrace (n+1) μ (readoutSq g)).re else (twoTrace n μ A A).re := by
    simp only [expval, ContinuousLinearMap.comp_apply, sumLocal, sum_apply,
      map_sum, inner_sum, Complex.re_sum, pair]
    rw [Finset.sum_comm]
  change variance (sumLocal (n+2) A) ψ = _
  rw [variance, hs, hm]
  let D := ∑ i : Fin (n+2), ∑ j : Fin (n+2),
    if i=j then (oneTrace (n+1) μ (readoutSq g)).re else (twoTrace n μ A A).re
  change D - (particles n*(oneTrace (n+1) μ A).re)^2 =
    particles n * ((D / particles n) - particles n*(oneTrace (n+1) μ A).re^2)
  have hn : particles n ≠ 0 := by dsimp [particles]; positivity
  field_simp

/-- Conversion from the unnormalized transverse sum to the normalized
Wineland trial. All scalar operations are exact at finite N. -/
theorem witness_of_moments {n : ℕ} (μ : ℝ) (ψ : Space (n+2))
    (hm : expval (jx (n+2)) ψ = particles n/2 * (oneTrace (n+1) μ X).re)
    (hv : variance (sumLocal (n+2) (readout (gain n (Real.sin μ)))) ψ =
      particles n * collectiveRaw n μ) :
    particles n * variance (axis n μ) ψ / (expval (jx (n+2)) ψ)^2 = witnessXiSq n μ := by
  let g := gain n (Real.sin μ)
  change particles n * variance (transverse (n+2) (unitScale g) (-g*unitScale g)) ψ / _ = _
  rw [transverse_sumLocal, variance_rsmul, hv,hm]
  have hn : particles n ≠ 0 := by dsimp [particles]; positivity
  dsimp only [witnessXiSq]
  rw [div_pow,unitScale,inv_pow,Real.sq_sqrt (by positivity)]
  by_cases hz : (oneTrace (n+1) μ X).re=0
  · simp [hz]
  · dsimp only [g]
    field_simp

theorem ideal_mean (n : ℕ) (μ : ℝ) :
    expval (jx (n+2)) (ideal μ (n+2)) = particles n/2 * (oneTrace (n+1) μ X).re :=
  polar_mean μ _ (one_site (n+1) μ X)

/-- Full Hilbert-space readout of the OAT state on N=n+2 concrete qubits. -/
theorem ideal_witness (n : ℕ) (μ : ℝ) :
    particles n * variance (axis n μ) (ideal μ (n+2)) /
      (expval (jx (n+2)) (ideal μ (n+2)))^2 = witnessXiSq n μ := by
  apply witness_of_moments μ _ (ideal_mean n μ)
  exact variance_sum μ _ (one_site (n+1) μ) (two_sites n μ)

end Squeezing.CollectiveTraces
