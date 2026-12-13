module

public import Squeezing.HybridCasimir
public import Squeezing.ThermalQuench

@[expose] public section


/-! Physical spin moments of a signed x-product after one-axis twisting. -/
noncomputable section
namespace Squeezing.SignedReadout
open ThermalQuench OAT SpinTraces ChainOperators CollectiveTraces Exchange GuardHilbert
open scoped BigOperators InnerProductSpace

variable {N : ℕ}

def weight (b x : Config N) : ℂ := ∏ i, basisPhase (b i) (x i)
def gauge (b : Config N) (v : Space N) : Space N := WithLp.toLp 2 (fun x => weight b x*v x)
def twisted (b : Config N) (μ : ℝ) : Space N := gauge b (SpinTraces.ideal μ N)

private theorem phase_unit (b x : Bool) : basisPhase b x * star (basisPhase b x)=1 := by
  cases b <;> cases x <;> norm_num [basisPhase,sgn]

private theorem weight_update (b x : Config N) (i : Fin N) (u : Bool) :
    weight b (Function.update x i u) = weight b x * star (basisPhase (b i) (x i)) * basisPhase (b i) u := by
  let r := ∏ j ∈ Finset.univ.erase i, basisPhase (b j) (x j)
  have hx : weight b x = basisPhase (b i) (x i)*r :=
    (Finset.mul_prod_erase _ _ (Finset.mem_univ i)).symm
  have hu : weight b (Function.update x i u) = basisPhase (b i) u * r := by
    unfold weight
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),Function.update_self]
    congr 1
    apply Finset.prod_congr rfl
    intro j hj
    rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
  rw [hx,hu]
  linear_combination -r*basisPhase (b i) u * (phase_unit (b i) (x i))

private theorem gauge_inner (b : Config N) (v w : Space N) :
    ⟪gauge b v,gauge b w⟫_ℂ = ⟪v,w⟫_ℂ := by
  simp only [PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro x _
  have hu : weight b x * star (weight b x) = 1 := by
    simp only [weight,star_prod,←Finset.prod_mul_distrib,phase_unit,Finset.prod_const_one]
  change (weight b x*w x)*star (weight b x*v x) = w x*star (v x)
  rw [star_mul]
  linear_combination w x*star (v x)*hu

private theorem local_gauge (b : Config N) (A : Bool → Bool → ℂ) (i : Fin N) (v : Space N) :
    localOp A i (gauge b v) = gauge b (localOp (conjugated (b i) A) i v) := by
  apply PiLp.ext
  intro x
  change (∑ u, A (x i) u * (weight b (Function.update x i u)*v (Function.update x i u))) =
    weight b x * (∑ u, conjugated (b i) A (x i) u * v (Function.update x i u))
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u _
  rw [weight_update]
  unfold conjugated
  ring

theorem signed_one (n : ℕ) (b : Config (n+1)) (μ : ℝ) (A : Bool → Bool → ℂ) (i : Fin (n+1)) :
    ⟪twisted b μ,localOp A i (twisted b μ)⟫_ℂ = oneTrace n μ (conjugated (b i) A) := by
  rw [twisted,local_gauge,gauge_inner,one_site]

theorem signed_two (n : ℕ) (b : Config (n+2)) (μ : ℝ) (A B : Bool → Bool → ℂ)
    (i j : Fin (n+2)) (h : i≠j) :
    ⟪twisted b μ,localOp A i (localOp B j (twisted b μ))⟫_ℂ =
      twoTrace n μ (conjugated (b i) A) (conjugated (b j) B) := by
  rw [twisted,local_gauge,local_gauge,gauge_inner,two_sites n μ _ _ i j h]

theorem signed_mean (n : ℕ) (b : Config (n+2)) (μ : ℝ) :
    expval (jx (n+2)) (twisted b μ) =
      (∑ i, (oneTrace (n+1) μ (conjugated (b i) X)).re)/2 := by
  rw [jx_sumLocal, expval_rsmul]
  simp only [expval,sumLocal,sum_apply,inner_sum, Complex.re_sum,signed_one]
  ring

theorem signed_transverse_zero (n : ℕ) (b : Config (n+2)) (μ g : ℝ) :
    expval (sumLocal (n+2) (readout g)) (twisted b μ) = 0 := by
  simp [expval,sumLocal,sum_apply,inner_sum,signed_one,signed_readout_mean]

theorem signed_variance (n : ℕ) (b : Config (n+2)) (μ p : ℝ) :
    variance (sumLocal (n+2) (readout (p*gain n (Real.sin μ) : ℝ))) (twisted b μ) =
      particles n * signedTraceRaw n μ p b := by
  let g := p*gain n (Real.sin μ)
  let A := readout (g:ℂ)
  let ψ := twisted b μ
  have pair (i j : Fin (n+2)) : (⟪ψ,localOp A i (localOp A j ψ)⟫_ℂ).re =
    if i=j then (oneTrace (n+1) μ (conjugated (b i) (readoutSq g))).re
    else (twoTrace n μ (conjugated (b i) A) (conjugated (b j) A)).re := by
    split_ifs with he
    · subst j
      rw [same_site]
      exact congrArg Complex.re (signed_one (n+1) b μ (readoutSq g) i)
    · exact congrArg Complex.re (signed_two n b μ _ _ i j he)
  let D := ∑ i : Fin (n+2), ∑ j : Fin (n+2), if i=j then
    (oneTrace (n+1) μ (conjugated (b i) (readoutSq g))).re else
    (twoTrace n μ (conjugated (b i) A) (conjugated (b j) A)).re
  have hs : expval ((sumLocal (n+2) A).comp (sumLocal (n+2) A)) ψ = D := by
    simp only [expval,ContinuousLinearMap.comp_apply,sumLocal,sum_apply,
      map_sum,inner_sum,Complex.re_sum,pair,D]
    rw [Finset.sum_comm]
  change variance (sumLocal (n+2) A) ψ=_
  rw [variance,hs,signed_transverse_zero n b μ g]
  change D-0^2=particles n*(D/particles n)
  have hn : 0<particles n := by dsimp [particles]; positivity
  field_simp
  ring

theorem signed_contrast (n : ℕ) (b : Config (n+2)) (μ : ℝ) :
    (expval (jx (n+2)) (twisted b μ))^2 =
      (particles n)^2/4 * signedTraceContrast n μ b := by
  rw [signed_mean]
  unfold signedTraceContrast
  have hN : 0<particles n := by dsimp [particles]; positivity
  field_simp; ring

def signedAxis (n : ℕ) (μ p : ℝ) : Op (n+2) :=
  let g := p*gain n (Real.sin μ)
  transverse (n+2) (unitScale g) (-g*unitScale g)

theorem physical_ratio (n : ℕ) (b : Config (n+2)) (μ p : ℝ) :
    particles n * variance (signedAxis n μ p) (twisted b μ) /
      (expval (jx (n+2)) (twisted b μ))^2 = ThermalQuench.witnessXiSq n μ p b := by
  let g := p*gain n (Real.sin μ)
  change particles n*variance (transverse (n+2) (unitScale g) (-g*unitScale g)) _ / _ = _
  rw [transverse_sumLocal,variance_rsmul,signed_variance,signed_contrast]
  unfold ThermalQuench.witnessXiSq
  change particles n*((unitScale g/2)^2*(particles n*signedTraceRaw n μ p b)) /
    ((particles n)^2/4*signedTraceContrast n μ b) =
      signedTraceRaw n μ p b/((1+g^2)*signedTraceContrast n μ b)
  rw [div_pow,unitScale,inv_pow,Real.sq_sqrt (by positivity)]
  have hn : 0<particles n := by dsimp [particles]; positivity
  by_cases hc : signedTraceContrast n μ b = 0
  · simp [hc]
  · field_simp; ring

theorem witness_of_bound (n : ℕ) (b : Config (n+2)) (μ p q : ℝ)
    (hc : 0<signedTraceContrast n μ b) (hq : ThermalQuench.witnessXiSq n μ p b ≤ q) :
    Conjecture.squeezeWitness (twisted b μ) q := by
  let ψ := twisted b μ
  let g := p*gain n (Real.sin μ)
  have hn : 0<particles n := by dsimp [particles]; positivity
  have hm : 0<(expval (jx (n+2)) ψ)^2 := by
    rw [show ψ=twisted b μ from rfl,signed_contrast]; positivity
  have hy : expval (Conjecture.jy (n+2)) ψ = 0 := by
    have ht := transverse_sumLocal (n+2) 1 0
    have heq : Conjecture.jy (n+2) = ((1/2:ℝ):ℂ) • sumLocal (n+2) (readout 0) := by
      simpa [Conjecture.jy] using! ht
    rw [heq,expval_rsmul]
    have h0 := signed_transverse_zero n b μ 0
    simpa [ψ] using! congrArg (fun x : ℝ => (1/2)*x) h0
  have hz : expval (jz (n+2)) ψ = 0 := by
    rw [HybridCasimir.z_halfSpin]
    rw [HybridCasimir.halfSpin, ←show (((1/2:ℝ):ℂ)) = (1/2:ℂ) by norm_num,expval_rsmul]
    change (1/2:ℝ)*expval (sumLocal (n+2) Z) (twisted b μ) = 0
    have ht (i : Fin (n+2)) : oneTrace (n+1) μ (conjugated (b i) Z)=0 := by
      rw [show conjugated (b i) Z = Z from funext (fun x => funext (signed_Z (b i) x)),
        trace_Z]
    simp [expval,sumLocal,sum_apply,inner_sum,signed_one,ht]
  change Conjecture.squeezeWitness ψ q
  simp [Conjecture.squeezeWitness,hy,hz,hm]
  refine ⟨0,unitScale g,-g*unitScale g,?_,by simp,?_⟩
  · simp only [unitScale]
    rw [mul_pow (-g),neg_sq,inv_pow,Real.sq_sqrt (by positivity)]
    field_simp
    ring
  · have h := (div_le_iff₀ hm).mp ((physical_ratio n b μ p).le.trans hq)
    have hzOp : ((0:ℝ):ℂ) • jx (n+2) = 0 := by
      ext v x; change ((0:ℝ):ℂ)*(jx (n+2) v x)=0; simp
    rw [hzOp,zero_add]
    simpa [signedAxis,particles,g,ψ,neg_mul] using! h

/-- Genuine normalized transverse spin readout for each signed input with
positive polarization imbalance. -/
theorem signed_scalable_witness (n : ℕ) (hn : 2≤n) (b : Config (n+2)) (p : ℝ)
    (hp0 : 0<p) (hp1 : p≤1) (hsign : (∑ i,sgn (b i))=p*particles n) :
    ∃ μ : ℝ, 0≤μ ∧ particles n*μ ≤ (Real.pi/2)*Real.sqrt (Real.sqrt (particles n)) ∧
      Conjecture.squeezeWitness (twisted b μ) (24/(p^4*Real.sqrt (particles n))) := by
  obtain ⟨μ,hμ,ht,hc,hq⟩ := signed_scalable n hn b p hp0 hp1 hsign
  exact ⟨μ,hμ,ht,witness_of_bound n b μ p _ ((by positivity : 0<p^2/2).trans_le hc) hq⟩

end Squeezing.SignedReadout
