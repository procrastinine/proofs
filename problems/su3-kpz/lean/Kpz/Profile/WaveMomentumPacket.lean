module

public import Kpz.Profile.WaveMomentumBase
public import Kpz.Profile.WaveMomentumScale

/-!
# Recovering the joint image from a finite packet

One initial packet suffices. The space-time correlations identify its
two-dimensional distribution by the uniqueness theorem for characteristic
functions. Dividing away its positive density then identifies the joint
image on the infinite cut measure. The other coordinates of the momentum
path can have arbitrary dependence on this pair.
-/

@[expose] public section

noncomputable section

open Real Set Filter MeasureTheory
open scoped Topology ENNReal

namespace Kpz.Profile.UniformColour.Certificate.Clock

open Kpz.Transport

variable {Ω : Type*} [MeasurableSpace Ω] {M : ℝ → ℝ → ℂ} {μ : ProbabilityMeasure ℝ}

private lemma linear_pair (L : StrongDual ℝ (ℝ × ℝ)) (z : ℝ × ℝ) :
    L z = L (1,0)*z.1 + L (0,1)*z.2 := by
  have he : z = z.1 • ((1,0) : ℝ × ℝ) + z.2 • ((0,1) : ℝ × ℝ) := by
    ext <;> simp
  calc
    _ = L (z.1 • ((1,0) : ℝ × ℝ) + z.2 • ((0,1) : ℝ × ℝ)) := congrArg L he
    _ = _ := by rw [map_add,map_smul,map_smul]; simp only [smul_eq_mul,mul_comm]

private lemma joint_unique {α β : Measure (ℝ × ℝ)} [IsFiniteMeasure α] [IsFiniteMeasure β]
    (h : ∀ x t, (∫ z, phase (x*z.1 + t*z.2) ∂α) = ∫ z, phase (x*z.1 + t*z.2) ∂β) :
    α = β := by
  apply Measure.ext_of_charFunDual
  funext L
  rw [charFunDual_apply,charFunDual_apply]
  have he (z : ℝ × ℝ) : Complex.exp (L z * Complex.I) =
      phase (L (1,0)*z.1 + L (0,1)*z.2) := by
    rw [linear_pair L z,mul_comm,phase]
  simp_rw [he]
  exact h _ _

lemma packet_formula (μ : ProbabilityMeasure ℝ) (x t : ℝ) :
    (∫ z, phase (x*z.1 + t*z.2) ∂(packetMeasure.prod (μ : Measure ℝ)).map pairAt) =
      ∫ k, phase (x*(-k)) * charFun (μ : Measure ℝ) (t*time k) ∂packetMeasure := by
  let f := fun z : ℝ × ℝ => phase (x*z.1 + t*z.2)
  have hm : Measurable f := by unfold f phase; fun_prop
  have hi : Integrable (fun z => f (pairAt z)) (packetMeasure.prod (μ : Measure ℝ)) := by
    apply (integrable_const (1:ℝ)).mono' (hm.comp pairAt_measurable).aestronglyMeasurable
    exact .of_forall fun z => (Complex.norm_exp_I_mul_ofReal _).le
  rw [integral_map pairAt_measurable.aemeasurable hm.aestronglyMeasurable,
    integral_prod _ hi]
  apply integral_congr_ae
  filter_upwards with k
  rw [charFun_apply_real,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with w
  simp only [f,pairAt,phase,Complex.ofReal_add,Complex.ofReal_mul]
  rw [← Complex.exp_add]
  congr 1
  ring

/-- The spectral variables of one finite packet. -/
structure Packet (Ω : Type*) [MeasurableSpace Ω] where
  law : ProbabilityMeasure Ω
  p : ℝ → Ω → ℝ
  ω : Ω → ℝ
  momentum : ∀ b, Measurable (p b)
  frequency : Measurable ω

namespace Packet

variable (P : Packet Ω)

/-- This test uses the microscopic correlations alone. It does not
refer to the limiting frequency, the spatial profile or the cut cost. -/
def Represents (M : ℝ → ℝ → ℂ) : Prop :=
  ∀ x t, Tendsto (fun N => packetCorrelation M N x t) atTop
    (𝓝 (∫ y, phase (x*P.p 0 y + t*P.ω y) ∂(P.law : Measure Ω)))

theorem image (hs : ScalarLimit M μ) (hp : P.Represents M) :
    (P.law : Measure Ω).map (fun y => (P.p 0 y,P.ω y)) =
      (packetMeasure.prod (μ : Measure ℝ)).map pairAt := by
  apply joint_unique
  intro x t
  have hm : Measurable fun z : ℝ × ℝ => phase (x*z.1 + t*z.2) := by
    unfold phase
    fun_prop
  rw [integral_map ((P.momentum 0).prodMk P.frequency).aemeasurable hm.aestronglyMeasurable,
    packet_formula]
  exact tendsto_nhds_unique (hp x t) (hs.packet x t)

end Packet

/-- The Radon-Nikodym factor from the finite packet to the cut. -/
def cutWeight (k : ℝ) : ℝ≥0∞ := ENNReal.ofReal ((weight 1 k / (2*π)) / packetDensity k)

lemma cutWeight_measurable : Measurable cutWeight := by
  unfold cutWeight packetDensity weight
  fun_prop

lemma cutWeight_neg (k : ℝ) : cutWeight (-k) = cutWeight k := by
  simp only [cutWeight,packetDensity,weight,abs_neg]

theorem packet_unweight : packetMeasure.withDensity cutWeight = momentumMeasure := by
  have hρ : Measurable (fun k => ENNReal.ofReal (packetDensity k)) := by
    unfold packetDensity
    fun_prop
  rw [packetMeasure,← withDensity_mul volume hρ cutWeight_measurable,momentumMeasure]
  congr 1
  funext k
  have hk := packetDensity_pos k
  rw [Pi.mul_apply,cutWeight,← ENNReal.ofReal_mul hk.le,mul_div_cancel₀ _ hk.ne']

lemma map_density {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (ν : Measure X) {f : X → Y} {g : Y → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) :
    (ν.withDensity (fun x => g (f x))).map f = (ν.map f).withDensity g := by
  ext s hs
  rw [Measure.map_apply hf hs,withDensity_apply _ (hf hs),withDensity_apply _ hs,
    setLIntegral_map hs hg hf]

namespace Packet

variable (P : Packet Ω)

/-- Recover the cut from the finite probability law. -/
def toCut : Cut Ω where
  ν := (P.law : Measure Ω).withDensity (fun y => cutWeight (P.p 0 y))
  p := P.p
  ω := P.ω

theorem jointImage_of_map
    (h : (P.law : Measure Ω).map (fun y => (P.p 0 y,P.ω y)) =
      (packetMeasure.prod (μ : Measure ℝ)).map pairAt) : JointImage P.toCut μ := by
  refine ⟨P.momentum,P.frequency,?_⟩
  have hm : Measurable fun z : ℝ × ℝ => cutWeight z.1 := cutWeight_measurable.comp measurable_fst
  change ((P.law : Measure Ω).withDensity (fun y => cutWeight (P.p 0 y))).map
    (fun y => (P.p 0 y,P.ω y)) = _
  rw [map_density _ ((P.momentum 0).prodMk P.frequency) hm,h,
    ← map_density _ pairAt_measurable hm,← packet_unweight,
    prod_withDensity_left cutWeight_measurable]
  simp only [pairAt,cutWeight_neg]

/-- One packet and pointwise convergence at small momentum determine
the entire joint image, including its normalization. -/
theorem jointImage (hs : ScalarLimit M μ) (hp : P.Represents M) :
    JointImage P.toCut μ := P.jointImage_of_map (P.image hs hp)

end Packet

end Kpz.Profile.UniformColour.Certificate.Clock
