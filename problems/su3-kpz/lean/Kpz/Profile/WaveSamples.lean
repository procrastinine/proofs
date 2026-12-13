import Kpz.Profile.WaveConditional
import Kpz.Profile.WavePoisson

/-!
# Momentum conditioning for a sampled list

Each row is diagonal in a common representation of the charge. Taking
products there and applying Fourier uniqueness gives the conditional
expectation of every finite list. Joint measurability then permits a
single exceptional set of momenta for the sampled lists.
-/
noncomputable section

open Filter Topology Matrix MeasureTheory ProbabilityTheory Kpz.Lax Kpz.CurrentBound
  Kpz.Rows Kpz.Rows.Gate Kpz.Setting Kpz.Fibre Kpz.Transport Kpz.ZeroMomentum
open scoped InnerProductSpace ComplexConjugate ProbabilityTheory ENNReal

namespace Kpz.Profile.Cut

open Real Set

variable {d : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ}
  {Ω : Type*} [MeasurableSpace Ω] {κ : Kernel ℝ Ω}


variable {X : Type*} [MeasurableSpace X] {T : X → Hs d →L[ℂ] Hs d}
  {Q : Matrix (Fin d) (Fin d) ℂ} {D : ChargeSpectrum Q κ} {F : ℝ × Ω → X → ℂ}

omit [MeasurableSpace X] in
lemma Diagonal.sample (hd : ∀ x, Diagonal D (T x) (fun p => F p x))
    (s : Sample X) :
    Diagonal D (prefixOp T s.1 s.2) (fun p => sampleProduct (F p) s) := by
  obtain ⟨j,v⟩ := s
  induction j with
  | zero =>
    simp only [sampleProduct,Finset.range_zero,Finset.prod_empty]
    exact Diagonal.id D
  | succ j ih =>
    apply (ih.compose (hd (v j))).congr
    filter_upwards with p
    rw [sampleProduct,sampleProduct,Finset.prod_range_succ]

lemma measurable_overlap [IsMarkovKernel κ] (hm : Measurable (Function.uncurry F)) :
    Measurable (fun z : ℝ × Sample X =>
      spectralOverlap (κ z.1) (fun w => F (z.1,w)) z.2) := by
  let ρ : Kernel (ℝ × Sample X) Ω := κ.comap Prod.fst measurable_fst
  change Measurable (fun z : ℝ × Sample X =>
    ∫ w, (sampleProduct (F (z.1,w)) z.2).re ∂ρ z)
  apply StronglyMeasurable.measurable
  apply StronglyMeasurable.integral_kernel_prod_right
  exact ((joint_sampleProduct hm).re.comp ((measurable_snd.comp measurable_fst).prodMk
    ((measurable_fst.comp measurable_fst).prodMk measurable_snd))).stronglyMeasurable

theorem Diagonal.sample_conditional [IsMarkovKernel κ]
    (hd : ∀ x, Diagonal D (T x) (fun p => F p x)) (htr : trace q = 0)
    (hq : ev q = qv Q 0)
    (hm : Measurable (Function.uncurry F)) (hu : ∀ p x, ‖F p x‖ = 1)
    (hT : ∀ Y : Hs d, StronglyMeasurable fun x => T x Y)
    (hf : ∀ x k, Fibred k (T x))
    (μ : Measure (Sample X)) [IsProbabilityMeasure μ] :
    ∀ᵐ k ∂brillouin, ∀ᵐ s ∂μ,
      spectralOverlap (κ k) (fun w => F (k,w)) s = productAmplitude q T k s := by
  apply (Measure.ae_ae_comm (p := fun k s =>
    spectralOverlap (κ k) (fun w => F (k,w)) s = productAmplitude q T k s)
    (measurableSet_eq_fun (measurable_overlap hm) (productAmplitude_measurable htr hT hf))).mpr
  filter_upwards with s
  have hm' : Measurable (fun p => sampleProduct (F p) s) :=
    (joint_sampleProduct hm).comp measurable_prodMk_left
  have hu' : ∀ p, ‖sampleProduct (F p) s‖ = 1 := fun p => norm_sampleProduct (hu p) s
  have hh := (Diagonal.sample hd s).conditional hm' hu' (fun k => prefix_fibred hf k _ _)
    (a := chargeFibre q htr) hq
  filter_upwards [hh] with k hk
  have hi : Integrable (fun w => sampleProduct (F (k,w)) s) (κ k) :=
    (integrable_const (1:ℝ)).mono'
      (hm'.comp measurable_prodMk_left).aestronglyMeasurable (.of_forall fun _ => (hu' _).le)
  unfold spectralOverlap productAmplitude
  rw [prefix_eq q hf,chargeFibre_eq htr,← hk]
  exact integral_re hi

end Kpz.Profile.Cut
