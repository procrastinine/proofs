module

public import Quench.Protocol.MixedTrace

/-!
# A dimension-independent tube bound

A positive fraction e of the thermal circle is kept for complex
durations. Under a common upper bound on the pressures of the
individual pulse fields, the fractional traces satisfy the
holomorphic tube hypothesis. Their real parts of heat exactly
sum to one at every point of the tube.
-/

@[expose] public section
noncomputable section

open Filter Set Topology Complex

namespace Quench.Protocol

open scoped InnerProductSpace

variable {H κ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] [Fintype κ] {n : ℕ}
    {ρ σ : Density H} {X : κ → H →ₗ[ℂ] H}
    (hX : ∀ j, (X j).IsSymmetric) (c : ℕ → κ → ℝ)
    {M e : ℝ} {z : Fin n → ℂ}

theorem pulseProduct_bound (hn : ∀ i, 0 ≤ depth z i)
    (hp : ∀ i : Fin n, Real.log (gibbsRatio ρ (field_symmetric hX (c (i.val+1)))) ≤ M) :
    TraceBound (pulseProduct ρ hX c z) (∑ i, depth z i)
      (Real.exp (M * ∑ i, depth z i)) := by
  rw [pulseProduct,Finset.mul_sum,Real.exp_sum]
  apply TraceBound.chronology
  intro i
  have hi : (I*z i).re = depth z i := by simp [depth,mul_re]
  have he := heatedEvolution_bound ρ (field_symmetric hX (c (i.val+1)))
    (w := I*z i) (by rw [hi]; exact hn _)
  rw [hi] at he
  exact he.mono (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (hp i) (hn i)))

theorem fractionalTrace_bound (hρ : ρ.Faithful) (hσ : σ.Faithful)
    (hm : 0 ≤ M) (he : e ≤ 1) (hz : z ∈ budget (Fin n) e)
    (hp : ∀ i : Fin n, Real.log (gibbsRatio ρ (field_symmetric hX (c (i.val+1)))) ≤ M) :
    ‖fractionalTrace ρ σ hX c e z‖ ≤ Real.exp M := by
  have h₁ : (1-(e:ℂ)).re = 1-e := by simp
  have h₂ : ((e:ℂ) - I*(∑ i, z i)).re = e - ∑ i, depth z i := by
    simp [depth,mul_re,im_sum]
  have hs := hσ.heat_bound (z := 1-(e:ℂ)) (by rw [h₁]; exact sub_nonneg.mpr he)
  have ht := hρ.heat_bound (z := (e:ℂ)-I*(∑ i, z i)) (by rw [h₂]; exact sub_nonneg.mpr hz.2)
  have hh := (hs.mul ht).mul (pulseProduct_bound hX c hz.1 hp)
  rw [h₁,h₂,one_mul,one_mul,show 1-e+(e-∑ i, depth z i)+(∑ i,depth z i)=1 by ring] at hh
  exact hh.trace.trans (Real.exp_le_exp.mpr (mul_le_of_le_one_right hm (hz.2.trans he)))

theorem fractionalTrace_entire (ρ σ : Density H) (e : ℝ) :
    EntireLines (fractionalTrace ρ σ hX c e (n := n)) := by
  let E := stdOrthonormalBasis ℂ H
  intro g hg
  simp only [fractionalTrace,LinearMap.trace_eq_sum_inner _ E,mul_apply_eq_comp]
  refine Differentiable.fun_sum fun j _ => (innerSL ℂ (E j)).differentiable.comp ?_
  apply σ.heat_differentiable (differentiable_const _)
  apply ρ.heat_differentiable
  · exact (differentiable_const _).sub ((differentiable_const _).mul
      (Differentiable.fun_sum fun i _ => hg i))
  apply chronology_differentiable _ _ (differentiable_const _)
  exact fun i _ hv => heatedEvolution_differentiable _ _
    ((differentiable_const _).mul (hg i)) hv

section
variable {ι : Type*} {H : ι → Type*} [∀ i, NormedAddCommGroup (H i)]
    [∀ i, InnerProductSpace ℂ (H i)] [∀ i, FiniteDimensional ℂ (H i)]
    {ρ σ : ∀ i, Density (H i)} {X : ∀ i, κ → H i →ₗ[ℂ] H i}
    (hs : ∀ i j, (X i j).IsSymmetric) {l : Filter ι}

theorem fractional_tube (he : 0 < e) (he' : e ≤ 1) (hm : 0 ≤ M)
    (hρ : ∀ i, (ρ i).Faithful) (hσ : ∀ i, (σ i).Faithful)
    (hp : ∀ᶠ i in l, ∀ j : Fin n,
      Real.log (gibbsRatio (ρ i) (field_symmetric (hs i) (c (j.val+1)))) ≤ M) :
    Tube l (fun i => fractionalTrace (ρ i) (σ i) (hs i) c e (n := n)) e where
  positive := he
  entire i a b := fractionalTrace_entire (hs i) c (ρ i) (σ i) e (along a b)
    (fun j => by unfold along; fun_prop)
  bound := ⟨Real.exp M,Real.exp_pos _,hp.mono fun i hi _ hz =>
    fractionalTrace_bound (hs i) c (hρ i) (hσ i) hm he' hz hi⟩

end

end Quench.Protocol
end
