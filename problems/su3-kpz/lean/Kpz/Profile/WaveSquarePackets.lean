module

public import Kpz.Profile.WaveSquarePatch
public import Kpz.Profile.WaveSquareCompression

/-!
# Arc vectors for testing the shift commutator

One vector is the indicator of an arc and the other is a translated
indicator multiplied by the inverse Fourier mode. They have identical
norms, and their matrix element averages the scalar kernel.
-/

@[expose] public section

noncomputable section

open Real Set MeasureTheory
open scoped InnerProductSpace ComplexConjugate

namespace Kpz.Profile.UniformColour.Certificate.Square.Circle

open Schur

local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

theorem packet (x : ℝ) {a : ℝ} (ha : 0 < a) (hb : a ≤ π)
    (f : C(Point,ℂ)) (hf : ∀ z, ‖f z‖ = 1) :
    ∃ u : Space, u =ᵐ[law] (arc x a).indicator f ∧ ‖u‖^2 = a/π := by
  have hs := measurable_arc x a
  have hi : MemLp ((arc x a).indicator f) 2 law := f.continuous.memLp_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _) |>.indicator hs.nullMeasurableSet
  refine ⟨_,hi.coeFn_toLp,?_⟩
  have h : (∫ _ in arc x a, (1:ℂ) ∂law) = (a/π:ℝ) := by
    apply smul_right_injective ℂ (show (2*π:ℝ) ≠ 0 by positivity)
    dsimp only
    rw [← arc_integral (fun _ => (1:ℂ)) x hb,setIntegral_const,
      Real.volume_real_Ioc_of_le (neg_le_self ha.le)]
    simp only [Complex.real_smul,Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_neg,
      Complex.ofReal_div,Complex.ofReal_ofNat]
    have hp : (π:ℂ) ≠ 0 := by exact_mod_cast pi_ne_zero
    field_simp
    ring
  apply Complex.ofReal_injective
  have he (u : Space) : ⟪u,u⟫_ℂ = (‖u‖:ℂ)^2 := inner_self_eq_norm_sq_to_K _
  rw [Complex.ofReal_pow,← he,MeasureTheory.L2.inner_def,← h,
    ← integral_indicator hs]
  apply integral_congr_ae
  filter_upwards [hi.coeFn_toLp] with z hz
  rw [hz]
  by_cases hc : z ∈ arc x a
  · simp [hc,inner_self_eq_norm_sq_to_K,hf]
  · simp [hc]

lemma test_arcs (c : Kernels) (u v : Space) (x y a : ℝ)
    (hu : u =ᵐ[law] (arc x a).indicator (fun _ => (1:ℂ)))
    (hv : v =ᵐ[law] (arc y a).indicator (fun z => conj (mode 1 z))) :
    ⟪u,ideal.op (Kernels.lift c) v⟫_ℂ =
      ∫ z in arc x a, ∫ w in arc y a, c (z,w) * conj (mode 1 w) ∂law ∂law := by
  rw [Kernels.test c _ _ _ _ hu hv,← integral_indicator (measurable_arc x a)]
  apply integral_congr_ae
  filter_upwards with z
  by_cases hz : z ∈ arc x a
  · rw [indicator_of_mem hz,indicator_of_mem hz,map_one,one_mul,
      ← integral_indicator (measurable_arc y a)]
    apply integral_congr_ae
    filter_upwards with w
    by_cases hw : w ∈ arc y a <;> simp [hw]
  · rw [indicator_of_notMem hz,indicator_of_notMem hz,map_zero,zero_mul]


lemma sample_arcs {F : ℂ × ℂ → ℂ} {c : Kernels}
    (hf : ∀ x y : ℝ, c (phase x,phase y) = 2 * mode 1 (phase y) * F (x,y))
    (x y : ℝ) {a : ℝ} (hb : a ≤ π) :
    Angular.sample F x y a =
      (2 * π^2:ℝ) • ∫ z in arc x a,
        ∫ w in arc y a, c (z,w) * conj (mode 1 w) ∂law ∂law := by
  let g := fun z w => c (z,w) * conj (mode 1 w)
  let h := fun p : ℝ × ℝ => g (phase (x+p.1)) (phase (y+p.2))
  have hh : Continuous h := by
    unfold h g mode
    have hp := phase_continuous
    fun_prop
  have hi : IntegrableOn h (Angular.square a) (volume.prod volume) :=
    (hh.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  have he : Angular.patch F x y = fun p => (1/2:ℝ) • h p := by
    funext p
    have hu : mode 1 (phase (y+p.2)) * conj (mode 1 (phase (y+p.2))) = 1 := by
      rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,
        show ‖mode 1 (phase (y+p.2))‖ = 1 from _root_.Circle.norm_coe _]
      norm_num
    simp only [Angular.patch,h,g,hf,Complex.real_smul,Complex.ofReal_div,
      Complex.ofReal_one,Complex.ofReal_ofNat]
    linear_combination -F (((x+p.1:ℝ):ℂ),((y+p.2:ℝ):ℂ)) * hu
  rw [Angular.sample,he,integral_smul,Angular.square,setIntegral_prod _ hi]
  have hin (s : ℝ) : (∫ t in Ioc (-a) a, h (s,t)) =
      (2*π) • ∫ w in arc y a, g (phase (x+s)) w ∂law :=
    arc_integral (g (phase (x+s))) y hb
  simp_rw [hin]
  rw [integral_smul,arc_integral (fun z => ∫ w in arc y a, g z w ∂law) x hb,
    smul_smul,smul_smul,show 1/2 * (2*π) * (2*π) = 2*π^2 by ring]

theorem compression {F : ℂ × ℂ → ℂ} {K Z : Op Space} {c : Kernels}
    (hop : ideal.op (Kernels.lift c) = bracket K Z)
    (hf : ∀ x y : ℝ, c (phase x,phase y) = 2 * mode 1 (phase y) * F (x,y)) :
    Angular.Compression F K Z := by
  intro x y a ha hb
  obtain ⟨u,hu,h₁⟩ := packet x ha hb (1 : C(Point,ℂ)) (by simp)
  let v₀ : C(Point,ℂ) := ⟨fun z => conj (mode 1 z),by unfold mode; fun_prop⟩
  have hv₀ (z : Point) : ‖v₀ z‖ = 1 := by
    simpa only [v₀,ContinuousMap.coe_mk,RCLike.norm_conj] using
      (show ‖mode 1 z‖ = 1 from _root_.Circle.norm_coe _)
  obtain ⟨v,hv,h₂⟩ := packet y ha hb v₀ hv₀
  exact ⟨u,v,h₁,h₂,by rw [← hop,test_arcs c u v x y a hu hv,sample_arcs hf x y hb]⟩

theorem commutator {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} {m : ℕ}
    {W : ℂ → Ω → Operator m} {K₀ Z : Op Space} {c : Kernels}
    (hz : ∀ j : ℤ, Z (basis j) = basis (j+1))
    (hk : ∀ i : ℤ, K₀ (basis i) = if 0 ≤ i then basis i else -(basis i))
    (hc : ∀ x y, (mode 1 y - mode 1 x) * c (x,y) =
      2 * mode 1 y * (kernelMean ν W (mode 1 x,mode 1 y) - 1)) :
    let K := K₀ + ideal.op (Kernels.lift c)
    Angular.Compression (coordinates 1 (kernelMean ν W)) K Z ∧
      ∃ J, ideal.op J = bracket K Z ∧ ShiftKernel J ν W := by
  have hop := Kernels.op_commuted hz hk c
  refine ⟨compression hop ?_,_,hop,Kernels.shift_norm hc⟩
  intro x y
  rw [Kernels.commuted_value hc,mode_phase,mode_phase]
  rfl

end Kpz.Profile.UniformColour.Certificate.Square.Circle



