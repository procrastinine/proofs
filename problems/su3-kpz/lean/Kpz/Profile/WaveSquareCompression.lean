module

public import Kpz.Profile.WaveSquareStrip
public import Kpz.Profile.WaveSchurStrong

/-!
# Recovering the mean trace from two arc indicators

For intervals of angular radius a, the norms of the two indicator
functions are both √(a/π). This controls the average of the kernel by
a constant divided by a. On sufficiently short arcs the pointwise
variation is at most half its real supremum. Combining the two estimates
gives a bound in the full smaller annulus without a Laurent truncation.
-/

@[expose] public section

noncomputable section

open Real Set MeasureTheory
open scoped ComplexInnerProductSpace

namespace Kpz.Profile.UniformColour.Certificate.Square.Angular

open Schur

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {F : ℂ × ℂ → ℂ} {K Z : Op H} {L M a : ℝ}

def square (a : ℝ) := Ioc (-a) a ×ˢ Ioc (-a) a

def patch (F : ℂ × ℂ → ℂ) (x y : ℝ) (p : ℝ × ℝ) := F ((x+p.1:ℝ),(y+p.2:ℝ))

def sample (F : ℂ × ℂ → ℂ) (x y a : ℝ) : ℂ :=
  ∫ p in square a, patch F x y p ∂(volume.prod volume)

/-- Testing the commutator kernel with two indicator functions. The
second indicator includes the inverse of the spectral parameter. -/
def Compression (F : ℂ × ℂ → ℂ) (K Z : Op H) : Prop :=
  ∀ x y a : ℝ, 0 < a → a ≤ π → ∃ u v : H,
    ‖u‖^2 = a/π ∧ ‖v‖^2 = a/π ∧
    sample F x y a = (2*π^2 : ℝ) • ⟪u,bracket K Z v⟫

lemma Compression.sample_bound (h : Compression F K Z) (hk : ‖K‖ ≤ 2) (hz : ‖Z‖ ≤ 1)
    (x y : ℝ) (ha : 0 < a) (hb : a ≤ π) : ‖sample F x y a‖ ≤ 8*π*a := by
  obtain ⟨u,v,hu,hv,he⟩ := h x y a ha hb
  have hm : ‖u‖ = ‖v‖ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (hu.trans hv.symm)
  have hc : ‖bracket K Z‖ ≤ 4 := by
    apply (norm_sub_le _ _).trans
    linarith only [(norm_mul_le K Z).trans (mul_le_mul hk hz (norm_nonneg _) (by norm_num)),
      (norm_mul_le Z K).trans (mul_le_mul hz hk (norm_nonneg _) (by norm_num))]
  have hp := ((bracket K Z).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right hc (norm_nonneg v))
  rw [he,norm_smul,Real.norm_of_nonneg (by positivity)]
  refine le_trans (mul_le_mul_of_nonneg_left ((norm_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_left hp (norm_nonneg _))) (by positivity)) ?_
  rw [hm,show ‖v‖ * (4 * ‖v‖) = 4 * ‖v‖^2 by ring,hv]
  exact le_of_eq (by field_simp; ring)

private lemma square_size (ha : 0 < a) :
    ((volume : Measure ℝ).prod volume).real (square a) = (2*a)^2 := by
  rw [square,measureReal_prod_prod,Real.volume_real_Ioc_of_le (neg_le_self ha.le),
    sub_neg_eq_add,← two_mul,pow_two]

private lemma square_finite (f : ℝ × ℝ → ℂ) (hf : Continuous f) (a : ℝ) :
    IntegrableOn f (square a) (volume.prod volume) :=
  (hf.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
    (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)

lemma Strip.sample_error (h : Strip F L) (hL : 10^27 ≤ L) (hm : 1 ≤ M)
    (hb : RealBound F M) (x y : ℝ) :
    ‖sample F x y (arc L) - ((2*arc L)^2:ℝ) • F (x,y)‖ ≤ (2*arc L)^2 * (M/2) := by
  have ha := (arc_size hL).1
  have hi := square_finite (patch F x y)
    (h.analytic.continuous.comp (show Continuous
      (fun p : ℝ × ℝ => (((x+p.1:ℝ):ℂ),((y+p.2:ℝ):ℂ))) by fun_prop)) (arc L)
  have hj := square_finite (fun _ => F (x,y)) continuous_const (arc L)
  have hu : IntegrableOn (fun _ : ℝ × ℝ => M/2) (square (arc L)) (volume.prod volume) :=
    (continuous_const.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  have he : ∀ᵐ p ∂(volume.prod volume).restrict (square (arc L)),
      ‖patch F x y p - F (x,y)‖ ≤ M/2 := by
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)] with p hp
    exact h.oscillation hL hm hb x y (abs_le.mpr ⟨hp.1.1.le,hp.1.2⟩)
      (abs_le.mpr ⟨hp.2.1.le,hp.2.2⟩)
  have hw := norm_integral_le_of_norm_le hu he
  rw [integral_sub hi hj,setIntegral_const,setIntegral_const,square_size ha,smul_eq_mul] at hw
  exact hw

lemma Strip.real_estimate (h : Strip F L) (hL : 10^27 ≤ L) (hc : Compression F K Z)
    (hk : ‖K‖ ≤ 2) (hz : ‖Z‖ ≤ 1) : RealBound F (4*π / arc L) := by
  let S := Set.range (fun p : ℝ × ℝ => ‖F (p.1,p.2)‖)
  have hs : S.Nonempty := Set.range_nonempty _
  have hl : 0 < L := lt_of_lt_of_le (by norm_num) hL
  have hb : BddAbove S := by
    refine ⟨(cap L)^2,?_⟩
    rintro _ ⟨⟨x,y⟩,rfl⟩
    exact h.bounded _ _ (by simp; positivity) (by simp; positivity)
  let M := max 1 (sSup S)
  have hm : 1 ≤ M := le_max_left _ _
  have hr : RealBound F M :=
    fun x y => (le_csSup hb (show ‖F (x,y)‖ ∈ S from ⟨(x,y),rfl⟩)).trans (le_max_right _ _)
  obtain ⟨ha,ha',_⟩ := arc_size hL
  have hh : M ≤ M/2 + 2*π/arc L := by
    refine max_le ?_ (csSup_le hs ?_)
    · have hp : 1 ≤ 2*π/arc L := (le_div_iff₀ ha).mpr (by linarith only [ha,ha'])
      linarith only [hp,hm]
    rintro _ ⟨⟨x,y⟩,rfl⟩
    change ‖F (x,y)‖ ≤ _
    have he := h.sample_error hL hm hr x y
    rw [norm_sub_rev] at he
    have hg := (norm_le_norm_sub_add _ _).trans (add_le_add he (hc.sample_bound hk hz x y ha ha'))
    rw [norm_smul,Real.norm_of_nonneg (sq_nonneg _)] at hg
    apply le_of_mul_le_mul_left _ (show 0 < (2*arc L)^2 by positivity)
    apply hg.trans_eq
    field_simp
    ring
  intro x y
  apply (hr x y).trans
  linarith only [hh,show 4*π / arc L = 2 * (2*π / arc L) by ring]

theorem Strip.narrow_bound (h : Strip F L) (hL : 10^27 ≤ L) (hc : Compression F K Z)
    (hk : ‖K‖ ≤ 2) (hz : ‖Z‖ ≤ 1)
    {z w : ℂ} (hz' : |z.im| ≤ thickness L) (hw' : |w.im| ≤ thickness L) :
    ‖F (z,w)‖ ≤ 10^4 * L * log L := by
  obtain ⟨ha,ha',_⟩ := arc_size hL
  have hm : 1 ≤ 4*π / arc L := (le_div_iff₀ ha).mpr (by linarith only [ha,ha'])
  have hl : 1 < L := lt_of_lt_of_le (by norm_num) hL
  have hl' := zero_lt_one.trans hl
  have hg := Real.log_pos hl
  apply (h.small_shift hL hm (h.real_estimate hL hc hk hz) z w hz' hw').trans
  unfold arc
  field_simp
  linarith only [pi_lt_four]

end Kpz.Profile.UniformColour.Certificate.Square.Angular
