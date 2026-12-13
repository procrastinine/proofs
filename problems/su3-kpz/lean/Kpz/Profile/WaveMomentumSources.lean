module

public import Kpz.Profile.WaveMomentumShell

/-!
# A local first mean from source estimates on dyadic shells

A test is split at a radius R. On the inner disk one uses the source
estimate at finitely many dyadic scales. Outside the disk one uses the
one-plane bound in the strip. The number of inner pieces may depend
on both the strip width and the momentum band.
-/

@[expose] public section

noncomputable section

open Real Set Filter MeasureTheory
open scoped Topology

namespace Kpz.Profile.UniformColour.Certificate.Clock.Data

variable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} {D : Cut Ω}
  {d e K R A : ℝ} {c : Ω → ℝ} {f : ℝ → Ω → ℝ}

/-- One decomposition of the discrepancy at a fixed width, on a single
momentum band. The two powers in the bounds allow for both the average
and its first derivative. -/
structure SourcePieces (ν : Measure Ω) (c : Ω → ℝ) (d e K R A : ℝ) where
  count : ℕ
  inner : ℕ → Ω → ℝ
  outer : Ω → ℝ
  majorize : ∀ᵐ y ∂ν, |c y| ≤ (∑ n ∈ Finset.range count, |inner n y|) + |outer y|
  near : ∀ n ∈ Finset.range count,
    let S := R*(1/2)^n
    Integrable (inner n) ν ∧ (∫ y, |inner n y| ∂ν) ≤ A*(K*(S+S^2)*log (2*d/(S*√K)))
  far : Integrable outer ν ∧ (∫ y, |outer y| ∂ν) ≤ A*(e^2/R^2 + e^2/R^3)

lemma SourcePieces.bound (s : SourcePieces ν c d e K R A)
    (hc : AEStronglyMeasurable c ν) (hd : 0 < d) (hA : 0 ≤ A)
    (hk : 0 < K) (hr : 0 < R) (he : R^2*√K = e) (hm : R*√K ≤ 1) :
    Integrable c ν ∧
      (∫ y, |c y| ∂ν) ≤ A*(√K+1)*(8*√(2*d)+1)*√(R*√K) := by
  let g := fun n y => |s.inner n y|
  let N := Finset.range s.count
  have hi : ∀ n ∈ N, Integrable (g n) ν := fun n hn => (s.near n hn).1.abs
  have hj : Integrable (fun y => (∑ n ∈ N, g n y) + |s.outer y|) ν :=
    (integrable_finsetSum _ hi).add s.far.1.abs
  have hi' : Integrable c ν :=
    hj.mono' hc (s.majorize.mono fun _ hy => by rwa [Real.norm_eq_abs])
  refine ⟨hi',(integral_mono_ae hi'.abs hj s.majorize).trans ?_⟩
  rw [integral_add (integrable_finsetSum _ hi) s.far.1.abs,integral_finsetSum _ hi]
  apply (add_le_add (Finset.sum_le_sum fun n hn => (s.near n hn).2) s.far.2).trans
  rw [← Finset.mul_sum]
  apply (add_le_add (mul_le_mul_of_nonneg_left (source_sum hd hk hr hm s.count) hA)
    (mul_le_mul_of_nonneg_left (source_outer hk hr he hm) hA)).trans_eq
  ring

/-- A uniform constant in the shell bounds is sufficient. No summability
hypothesis in the band index is required. -/
def Sources (D : Cut Ω) (f : ℝ → Ω → ℝ) (d : ℝ) : Prop :=
  (∀ᶠ e : ℝ in 𝓝[>] 0, AEStronglyMeasurable (f e) D.ν) ∧
  ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ e : ℝ in 𝓝[>] 0,
    ∀ K R : ℝ, 0 < K → 4*e ≤ R → 2*R*√K ≤ 1 →
      Nonempty (SourcePieces (D.ν.restrict (annulus D K)) (f e) d e K R A)

theorem Sources.annular (h : Sources D f d) (hd : 0 < d) : Annular D f := by
  obtain ⟨hc,A,hA,hs⟩ := h
  refine ⟨hc,?_⟩
  intro M hm
  have hm' := zero_lt_one.trans_le hm
  refine ⟨A*(√M+1)*(8*√(2*d)+1),1/4,1/8,by positivity,by norm_num,by norm_num,?_⟩
  have hu : 0 < 1/16/√M := by positivity
  filter_upwards [hc,hs,self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hu)] with e hc' hs' he he'
  have he₀ : 0 < e := he
  intro K hK
  have hk := hK.1
  have hu' : e*√K ≤ 1/16 := (mul_le_mul_of_nonneg_left (sqrt_le_sqrt hK.2) he₀.le).trans
    ((le_div_iff₀ (by positivity : 0 < √M)).mp he'.le)
  obtain ⟨R,hr,h₀,h₁,h₂,h₃⟩ := source_radius he₀ hk hu'
  obtain ⟨s⟩ := hs' K R hk h₀ h₁
  obtain ⟨hi,hb⟩ := s.bound hc'.restrict hd hA hk hr h₂ (by linarith only [h₁])
  refine ⟨hi,hb.trans ?_⟩
  rw [h₃,← mul_assoc]
  gcongr
  exact hK.2

end Kpz.Profile.UniformColour.Certificate.Clock.Data
