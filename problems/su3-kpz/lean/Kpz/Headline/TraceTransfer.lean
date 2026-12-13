import Kpz.Headline.TraceReadout

/-!
# Stationarity of the phase laws

Translations of the limiting phase process need not come from point
transformations on the spectral space. Instead we compare countable
observations. Appending two families which recover the original momentum,
one before and one after the affine change, excludes any mass where all
coordinates are the identity.
-/

noncomputable section

open Set Real Filter MeasureTheory
open scoped Topology ComplexConjugate ENNReal

namespace Kpz.Profile.UniformColour.Certificate.Angular.RankOne

open Kpz.Headline.Static.Torus Kpz.Profile.Scatter

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {F : Ω → ℝ × ℝ → ℂ}
  {n : ℕ} [NeZero n] {Q : SquareMatrix n} {c b : ℝ} {ι : Type}

open Spatial

/-- Data at the origin, before constructing the remaining coordinates. -/
structure Source (D : Cut Ω) (F : Ω → ℝ × ℝ → ℂ) (Q : SquareMatrix n) : Prop where
  regular : Regular D.ν F
  classical : Classical D.ν F Q
  symmetric : Symmetric D.ν F
  origin : Origin D F n
  measurable : Measurable (D.p 0)
  nonzero : ∀ᵐ y ∂D.ν, D.p 0 y ≠ 0

variable {D : Cut Ω} {s : ι → RowLabel} [Countable ι]

lemma Spatial.Sequence.active (A : Spatial.Sequence) (hp : A.read F 0 =ᵐ[D.ν] D.p 0)
    (hz : ∀ᵐ y ∂D.ν, D.p 0 y ≠ 0) :
    ∀ᵐ y ∂D.ν, ∃ i, F y (A.width i,0) ≠ 1 := by
  filter_upwards [hp,hz] with y he hy
  by_contra! H
  exact hy (he.symm.trans (A.read_zero 0 y H))

namespace Source

variable (h : Source D F Q)
include h

theorem transform (hw : ∀ i, (s i).r ≤ 1) (hc : 0 < c) (b : ℝ)
    (hw' : ∀ i, c*(s i).r ≤ 1) :
    D.ν.map (signs (moved c b F) s) = ENNReal.ofReal (c^2) • D.ν.map (signs F s) := by
  obtain ⟨A,hA,hp⟩ := h.origin.sequence h.regular h.measurable
    (lt_min zero_lt_one (lt_min hc (inv_pos.mpr hc)))
  have ha := A.active hp h.nonzero
  let r : ι ⊕ A.Index ⊕ A.Index → RowLabel := Sum.elim s
    (Sum.elim (A.labels 0) (fun i => ⟨-b/c,A.width i/c,div_pos (A.pos _ _) hc⟩))
  have hw₀ : ∀ i, (r i).r ≤ 1 := by
    rintro (i|i|i)
    · exact hw i
    · exact (hA i).trans (min_le_left _ _)
    · exact (div_le_one hc).mpr ((hA i).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hw₁ : ∀ i, c*(r i).r ≤ 1 := by
    rintro (i|i|i)
    · exact hw' i
    · change c*A.width i ≤ 1
      rw [mul_comm]
      apply (le_div_iff₀ hc).mp
      rw [one_div]
      exact ((hA i).trans ((min_le_right _ _).trans (min_le_right _ _)))
    · change c*(A.width i/c) ≤ 1
      rw [mul_div_cancel₀ _ hc.ne']
      exact (hA i).trans (min_le_left _ _)
  have ha₀ : ∀ᵐ y ∂D.ν, ∃ i, signs F r y i ≠ 1 :=
    ha.mono fun _ ⟨i,hi⟩ => ⟨.inr (.inl i),hi⟩
  have ha₁ : ∀ᵐ y ∂D.ν, ∃ i, signs (moved c b F) r y i ≠ 1 := by
    filter_upwards [ha] with y hy
    obtain ⟨i,hi⟩ := hy
    refine ⟨.inr (.inr i),?_⟩
    change F y (c*(A.width i/c),c*(-b/c)+b) ≠ 1
    rwa [mul_div_cancel₀ _ hc.ne',mul_div_cancel₀ _ hc.ne',neg_add_cancel]
  let project := fun z : ι ⊕ A.Index ⊕ A.Index → ℂ => fun i : ι => z (.inl i)
  have hm : Measurable project := Measurable.of_eval fun i => measurable_pi_apply _
  have he := congrArg (Measure.map project)
    (h.classical.signs_of_nontrivial h.regular h.symmetric hw₀ hc b hw₁ ha₀ ha₁)
  have hf : ∀ z, Measurable (fun y => moved c b F y z) := fun _ => h.regular.measurable _
  rw [Measure.map_smul _ hm.aemeasurable,Measure.map_map hm (signs_measurable hf r),
    Measure.map_map hm (signs_measurable h.regular.measurable r)] at he
  exact he

theorem translate (hw : ∀ i, (s i).r ≤ 1) (b : ℝ) :
    D.ν.map (signs (moved 1 b F) s) = D.ν.map (signs F s) := by
  simpa using h.transform hw zero_lt_one b (by simpa using hw)

theorem read_shift (A : Spatial.Sequence) (hw : ∀ i, A.width i ≤ 1)
    (hs : ∀ i, (s i).r ≤ 1) (b : ℝ) :
    D.ν.map (fun y => (A.read F b y,signs (moved 1 b F) s y)) =
      D.ν.map (fun y => (A.read F 0 y,signs F s y)) := by
  let r : A.Index ⊕ ι → RowLabel := Sum.elim (A.labels 0) s
  have hr : ∀ i, (r i).r ≤ 1 := by
    rintro (i|i)
    · exact hw i
    · exact hs i
  let G := fun z : A.Index ⊕ ι → ℂ => (A.limit (fun j => z (.inl j)),fun i : ι => z (.inr i))
  have hm : Measurable G :=
    (A.measurable_limit.comp (Measurable.of_eval fun _ => measurable_pi_apply _)).prodMk
      (Measurable.of_eval fun _ => measurable_pi_apply _)
  have he := congrArg (Measure.map G) (h.translate hr b)
  have hf : ∀ z, Measurable (fun y => moved 1 b F y z) := fun _ => h.regular.measurable _
  rw [Measure.map_map hm (signs_measurable hf r),
    Measure.map_map hm (signs_measurable h.regular.measurable r)] at he
  have he' : G ∘ signs (moved 1 b F) r = fun y => (A.read F b y,signs (moved 1 b F) s y) := by
    funext y
    refine Prod.ext ?_ rfl
    change A.limit (fun j => moved 1 b F y (A.width j,0)) = A.limit (signs F (A.labels b) y)
    simp only [moved,one_mul,zero_add]
    rfl
  rw [he'] at he
  exact he

end Source

end Kpz.Profile.UniformColour.Certificate.Angular.RankOne
