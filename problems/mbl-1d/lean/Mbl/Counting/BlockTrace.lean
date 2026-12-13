module

public import Mbl.Counting.BlockRetention
public import Mbl.Counting.Correction
public import Mbl.LateTime.Trace

/-!
# Identifying connected observations with tracial memory

A projective measurement can resolve more than the block charge.
Assigning a real value to each outcome covers any coarse reading
of interest. The two-time trace identity applies to arbitrary real
functions of this reading even when several outcomes have the same
value. The law of the joint experiment is specified separately from
the matrix identity, allowing an average over disordered Hamiltonians.
-/

@[expose] public section

noncomputable section

namespace Mbl.Counting

open Finset Matrix Mbl.TraceBasis Mbl.Memory MeasureTheory
open Mbl.LateTime (normalizedTrace)
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder

namespace Block

variable {K I : Type*} [Fintype K] [DecidableEq K] [Fintype I]
    {P : I → Matrix K K ℂ} {H : Matrix K K ℂ}

/-- The normalized trace of the observed function weights each
measurement sector by its relative dimension. -/
theorem charge_mean (hp : Projective P) (m : I → ℝ) :
    normalizedTrace (charge P m) = ∑ i, m i * hsSq (P i) := by
  rw [normalizedTrace,charge,trace_sum,Complex.re_sum,Finset.sum_div]
  refine sum_congr rfl fun i _ => ?_
  rw [hsSq,self_projection hp,trace_smul,Complex.smul_re,smul_eq_mul,mul_div_assoc]

/-- A measurement may distinguish many outcomes having the same
configuration on a given block. When each configuration has the
tracial weight of its product law, its charge sum has the required
marginal. For a projection hsSq is its rank divided by the dimension. -/
theorem product_mean {S : Type*} [Fintype S] [DecidableEq S] {n : ℕ}
    (s : Site S) (hp : Projective P) (x : I → Fin n → S)
    (hweight : ∀ y : Fin n → S, (∑ i, if x i = y then hsSq (P i) else 0) =
      ∏ k, s.prob (y k)) (f : ℝ → ℝ) :
    normalizedTrace (charge P (fun i => f (∑ k, s.value (x i k)))) = s.mean n f := by
  rw [charge_mean hp,Site.mean]
  simp_rw [← hweight,Finset.sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_eq_single_of_mem (x i) (mem_univ _)]
  · simp [mul_comm]
  · intro y _ h
    simp [Ne.symm h]

private theorem charge_second (hp : Projective P) (m : I → ℝ) :
    hsSq (charge P m) = ∑ i, (m i)^2 * hsSq (P i) := by
  have h : charge P m * charge P m = charge P (fun i => (m i)^2) := by
    change charge P m * ∑ i, m i • P i = ∑ i, (m i)^2 • P i
    rw [Matrix.mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_smul_comm,charge_left hp,smul_smul,sq]
  rw [hsSq,(charge_hermitian hp m).isSelfAdjoint.star_eq,h]
  exact charge_mean hp _

/-- The two-time measurement correlation is the Heisenberg
autocorrelation of the measured function of the charge. -/
theorem joint_corr (hH : H.IsHermitian) (hp : Projective P) (m : I → ℝ) (t : ℝ) :
    ∑ i, ∑ j, m i * m j * joint P (tracial K) (propagator H (-t)) i j =
      corr H (charge P m) t := by
  let W := joint P (tracial K) (propagator H (-t))
  have hu := propagator_unitary hH.isSelfAdjoint (-t)
  have h₁ : ∑ i, ∑ j, (m i)^2 * W i j = hsSq (charge P m) := by
    rw [charge_second hp]
    simp_rw [W,← Finset.mul_sum,fun i => (tracial_marginals hp hu i).1]
  have h₂ : ∑ i, ∑ j, (m j)^2 * W i j = hsSq (charge P m) := by
    rw [sum_comm,charge_second hp]
    simp_rw [W,← Finset.mul_sum,fun j => (tracial_marginals hp hu j).2]
  have h₃ : variance P m H t =
      ∑ i, ∑ j, ((m i)^2*W i j + (m j)^2*W i j - 2*(m i*m j*W i j)) := by
    unfold variance W
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    ring
  rw [variance_corr hH hp] at h₃
  simp only [sum_sub_distrib,sum_add_distrib,← Finset.mul_sum] at h₃
  simp only [← Finset.mul_sum] at h₁
  change ∑ i, ∑ j, m i * m j * W i j = _
  linarith

private theorem center_charge (hp : Projective P) (m : I → ℝ) (c : ℝ) :
    charge P (fun i => m i - c) = charge P m - c • (1 : Matrix K K ℂ) := by
  simp only [charge,sub_smul,sum_sub_distrib,← Finset.smul_sum,sum_projections hp]

/-- Centering before the two measurements subtracts the normalized
trace times the identity from the corresponding observable. -/
theorem centered_corr (hH : H.IsHermitian) (hp : Projective P) (m : I → ℝ) (t : ℝ) :
    let A := charge P m
    let c := normalizedTrace A
    ∑ i, ∑ j, (m i-c)*(m j-c) * joint P (tracial K) (propagator H (-t)) i j =
      corr H (A - c • (1 : Matrix K K ℂ)) t := by
  dsimp only
  rw [← center_charge hp,joint_corr hH hp]

theorem triangular_constant {T : ℝ} (hT : 0 < T) (c : ℝ) :
    triangular (fun _ => c) T = c := by
  have he (t : ℝ) : 2 * (T-t) / T ^ 2 * c = (2*c/T^2)*(T-t) := by ring
  unfold triangular
  simp_rw [he]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub (f := fun _ => T) (g := fun t => t)
      intervalIntegrable_const (continuous_id.intervalIntegrable 0 T),
    intervalIntegral.integral_const,integral_id,smul_eq_mul]
  field_simp
  ring

variable {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {μ : Measure Ω} {ν : Measure Ξ} {Y Z : Ω → ℝ}
    {m : I → ℝ} {A : Ξ → Matrix K K ℂ} {T : ℝ}

/-- The sampling law of a two-time experiment at infinite temperature.
The measure μ includes disorder, the observation time and the two
outcomes. The measure ν is the disorder law. The measured projections
can include the other sites, with m extracting only the block reading. -/
structure TracialLaw (μ : Measure Ω) (Y Z : Ω → ℝ) (ν : Measure Ξ)
    (A : Ξ → Matrix K K ℂ) (P : I → Matrix K K ℂ) (m : I → ℝ) (T : ℝ) : Prop where
  initial : Measurable Y
  final : Measurable Z
  test : ∀ F : ℝ → ℝ → ℝ, Integrable (fun ω => F (Y ω) (Z ω)) μ ∧
    (∫ ω, F (Y ω) (Z ω) ∂μ) = ∫ ξ, triangular (fun t =>
      ∑ i, ∑ j, F (m i) (m j) * joint P (tracial K) (propagator (A ξ) (-t)) i j) T ∂ν

namespace TracialLaw

variable [IsProbabilityMeasure ν] (law : TracialLaw μ Y Z ν A P m T)
    (hA : ∀ ξ, (A ξ).IsHermitian) (hp : Projective P) (hT : 0 < T)

include law hA hp hT in
/-- Both single-time means equal the same normalized trace after
sampling the time and disorder. -/
theorem means (f : ℝ → ℝ) :
    (∫ ω, f (Y ω) ∂μ) = normalizedTrace (charge P (f ∘ m)) ∧
    (∫ ω, f (Z ω) ∂μ) = normalizedTrace (charge P (f ∘ m)) := by
  have hu (ξ : Ξ) (t : ℝ) := propagator_unitary (hA ξ).isSelfAdjoint (-t)
  have h₁ (ξ : Ξ) (t : ℝ) :
      ∑ i, ∑ j, f (m i) * joint P (tracial K) (propagator (A ξ) (-t)) i j =
        normalizedTrace (charge P (f ∘ m)) := by
    simp_rw [← Finset.mul_sum,fun i => (tracial_marginals hp (hu ξ t) i).1,charge_mean hp]
    rfl
  have h₂ (ξ : Ξ) (t : ℝ) :
      ∑ i, ∑ j, f (m j) * joint P (tracial K) (propagator (A ξ) (-t)) i j =
        normalizedTrace (charge P (f ∘ m)) := by
    rw [sum_comm]
    simp_rw [← Finset.mul_sum,fun i => (tracial_marginals hp (hu ξ t) i).2,charge_mean hp]
    rfl
  constructor
  · refine (law.test (fun y _ => f y)).2.trans ?_
    simp_rw [h₁,triangular_constant hT,integral_const,probReal_univ,one_smul]
  · refine (law.test (fun _ z => f z)).2.trans ?_
    simp_rw [h₂,triangular_constant hT,integral_const,probReal_univ,one_smul]

include law hA hp hT in
/-- The usual tracial product distribution on a block need only be
checked at the level of the measured projectors. -/
theorem marginals {S : Type*} [Fintype S] {s : Site S} {n : ℕ}
    (hproduct : ∀ f : ℝ → ℝ, normalizedTrace (charge P (f ∘ m)) = s.mean n f) :
    Marginal s n μ Y ∧ Marginal s n μ Z := by
  refine ⟨⟨law.initial,fun f => ?_⟩,⟨law.final,fun f => ?_⟩⟩
  · exact (law.means hA hp hT f).1.trans (hproduct f)
  · exact (law.means hA hp hT f).2.trans (hproduct f)

include law hA hp hT in
/-- The connected statistical correlation used for retention is the
disorder average of the triangular time window of the tracial
autocorrelation of the centered matrix observable. -/
theorem memory [IsProbabilityMeasure μ] (f : ℝ → ℝ) :
    let B := charge P (f ∘ m)
    connected μ Y Z f =
      ∫ ξ, triangular (corr (A ξ) (B - normalizedTrace B • (1 : Matrix K K ℂ))) T ∂ν := by
  let c := normalizedTrace (charge P (f ∘ m))
  have hy : Integrable (fun ω => f (Y ω)) μ := (law.test (fun y _ => f y)).1
  have hz : Integrable (fun ω => f (Z ω)) μ := (law.test (fun _ z => f z)).1
  have hi : Integrable (fun ω => f (Y ω) * f (Z ω)) μ := (law.test (fun y z => f y*f z)).1
  obtain ⟨h₁,h₂⟩ := law.means hA hp hT f
  have hc : connected μ Y Z f = ∫ ω, (f (Y ω)-c)*(f (Z ω)-c) ∂μ := by
    have he (x y : ℝ) : (x-c)*(y-c) = x*y - x*c - c*y + c*c := by ring
    simp_rw [he]
    have hs : Integrable (fun ω => f (Y ω)*f (Z ω) - f (Y ω)*c) μ :=
      hi.sub (hy.mul_const c)
    have ht : Integrable (fun ω => f (Y ω)*f (Z ω) - f (Y ω)*c - c*f (Z ω)) μ :=
      hs.sub (hz.const_mul c)
    rw [integral_add ht (integrable_const _),
      integral_sub hs (hz.const_mul c),integral_sub hi (hy.mul_const c),
      integral_mul_const,integral_const_mul,integral_const,probReal_univ,one_smul,connected,h₁,h₂]
    unfold c
    ring
  refine hc.trans ((law.test (fun y z => (f y-c)*(f z-c))).2.trans ?_)
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
  exact congrArg (fun g => triangular g T) (funext (centered_corr (hA ξ) hp (f ∘ m)))

end TracialLaw

/-- Tracial memory of a function of the measured charge, centered
before averaging over the time and disorder. -/
def window (ν : Measure Ξ) (A : Ξ → Matrix K K ℂ) (P : I → Matrix K K ℂ)
    (m : I → ℝ) (T : ℝ) (f : ℝ → ℝ) :=
  let B := charge P (f ∘ m)
  ∫ ξ, triangular (corr (A ξ) (B - normalizedTrace B • (1 : Matrix K K ℂ))) T ∂ν

/-- Finite-volume block retention for actual projective measurements.
One common measurement resolves all sites, and m i j gives the reading
on the block between cuts i and j. Only the average single-cut mass is
required. Each block uses the same underlying Hamiltonian. -/
theorem tracial_retention [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {S : Type*} [Fintype S] {s : Site S} {ε R : ℝ}
    (hε : 0 < ε) (he : ε < 1/2) (hR : 0 ≤ R)
    (b : Measurements s μ (cuts ε) (spacing s ε R))
    (hprob : cuts ε * ε ≤ ∑ i, μ.real (b.event R i))
    {m : Fin (cuts ε) → Fin (cuts ε) → I → ℝ}
    (hlaw : ∀ i j, i ≠ j →
      TracialLaw μ (b.initial i j) (b.final i j) ν A P (m i j) T)
    (hA : ∀ ξ, (A ξ).IsHermitian) (hp : Projective P) (hT : 0 < T) :
    ∃ i j : Fin (cuts ε), i ≠ j ∧ ∃ θ : ℝ, |θ| ≤ width s R ∧
      ε^2/16 ≤ max (window ν A P (m i j) T (fun x => Real.cos (θ*x)))
        (window ν A P (m i j) T (fun x => Real.sin (θ*x))) := by
  obtain ⟨i,j,hij,θ,hθ,ht⟩ := b.retention hε he hR hprob
  refine ⟨i,j,hij,θ,hθ,?_⟩
  unfold Measurements.memory at ht
  rw [(hlaw i j hij).memory hA hp hT,(hlaw i j hij).memory hA hp hT] at ht
  exact ht

end Block

end Mbl.Counting
