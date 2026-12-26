import Kpz.ModeExclusion.SpatialBrownian
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence

/-!
# Independence of the noise on an interval

To replace the noise on a given interval, we divide a Brownian path
into the increments within the interval and those on its complement.
Both parts are random functions. Joint Gaussianity lets us prove their
independence by checking pairs of increments.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped ENNReal NNReal RealInnerProductSpace

namespace Kpz.ModeExclusion

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {B : Ω → ℝ → ℝ} {H : ℝ → Ω → ℝ → ℝ} {r : ℝ}

namespace SpatialBrownian

omit [IsProbabilityMeasure μ] in
lemma differences {ι : Type} (h : SpatialBrownian μ B) (a b : ι → ℝ) :
    IsGaussianProcess (fun i ω => B ω (b i) - B ω (a i)) μ where
  hasGaussianLaw I := by
    classical
    obtain ⟨z,hz⟩ := (I.image a ∪ I.image b).bddBelow
    let f : I → Set.Ici z := fun i =>
      ⟨a i, hz (mem_union_left _ (mem_image_of_mem a i.property))⟩
    let g : I → Set.Ici z := fun i =>
      ⟨b i, hz (mem_union_right _ (mem_image_of_mem b i.property))⟩
    let S := univ.image f ∪ univ.image g
    let L : (S → ℝ) →L[ℝ] (I → ℝ) := ContinuousLinearMap.pi fun i =>
      ContinuousLinearMap.proj ⟨g i,mem_union_right _ (mem_image_of_mem g (mem_univ i))⟩ -
      ContinuousLinearMap.proj ⟨f i,mem_union_left _ (mem_image_of_mem f (mem_univ i))⟩
    apply (((h.gaussian_from z).hasGaussianLaw S).map L).congr
    filter_upwards with ω
    ext i
    exact sub_sub_sub_cancel_right (B ω (b i)) (B ω (a i)) (B ω z)

omit [IsProbabilityMeasure μ] in
lemma disjoint {a b x y : ℝ} (h : SpatialBrownian μ B)
    (hab : a ≤ b) (hbx : b ≤ x) (hxy : x ≤ y) :
    IndepFun (fun ω => B ω b - B ω a) (fun ω => B ω y - B ω x) μ := by
  let t : Fin 4 → ℝ := ![a,b,x,y]
  have hm : Monotone t := by
    apply Fin.monotone_iff_le_succ.mpr
    intro i
    fin_cases i <;> simp [t] <;> assumption
  exact (h.independent 3 t hm).indepFun (by decide : (0:Fin 3) ≠ 2)

def clip (r y : ℝ) := max 0 (min y r)

def innerPart (r : ℝ) (b : ℝ → ℝ) (y : ℝ) := b (clip r y) - b 0

def outerPart (r : ℝ) (b : ℝ → ℝ) (y : ℝ) := b y - b (clip r y)

lemma clip_mem (hr : 0 ≤ r) (y : ℝ) : clip r y ∈ Set.Icc 0 r :=
  ⟨le_max_left _ _,max_le hr (min_le_right _ _)⟩

lemma clip_left {y : ℝ} (h : y ≤ 0) : clip r y = 0 :=
  max_eq_left ((min_le_left _ _).trans h)

lemma clip_right (hr : 0 ≤ r) {y : ℝ} (h : r ≤ y) : clip r y = r := by
  rw [clip, min_eq_right h, max_eq_right hr]

lemma clip_id {y : ℝ} (h : y ∈ Set.Icc 0 r) : clip r y = y := by
  rw [clip, min_eq_left h.2, max_eq_right h.1]

lemma split_at (h : SpatialBrownian μ B) (hr : 0 ≤ r) (s t : ℝ) :
    IndepFun (fun ω => outerPart r (B ω) s) (fun ω => innerPart r (B ω) t) μ := by
  unfold outerPart innerPart
  obtain ⟨ht,ht'⟩ := clip_mem hr t
  rcases le_total s 0 with hs|hs
  · rw [clip_left hs]
    simpa only [Pi.neg_def, neg_sub] using (h.disjoint hs le_rfl ht).neg_left
  rcases le_total r s with hs'|hs'
  · rw [clip_right hr hs']
    exact (h.disjoint ht ht' hs').symm
  simp only [clip_id (show s ∈ Set.Icc 0 r from ⟨hs,hs'⟩),sub_self]
  exact indepFun_const_left _ _

theorem split (h : SpatialBrownian μ B) (hr : 0 ≤ r) :
    IndepFun (outerPart r ∘ B) (innerPart r ∘ B) μ := by
  let X := fun s ω => outerPart r (B ω) s
  let Y := fun t ω => innerPart r (B ω) t
  have hg : IsGaussianProcess (Sum.elim X Y) μ := by
    convert h.differences (Sum.elim (clip r) (fun _ : ℝ => 0)) (Sum.elim id (clip r)) using 1
    funext i
    cases i <;> rfl
  have hx : ∀ s, HasGaussianLaw (X s) μ := fun s => hg.hasGaussianLaw_eval (Sum.inl s)
  have hy : ∀ t, HasGaussianLaw (Y t) μ := fun t => hg.hasGaussianLaw_eval (Sum.inr t)
  exact hg.indepFun_of_covariance_eq_zero (fun s => (hx s).aemeasurable)
    (fun t => (hy t).aemeasurable) fun s t => (h.split_at hr s t).covariance_eq_zero
      ((hx s).memLp (by simp)) ((hy t).memLp (by simp))

end SpatialBrownian

end Kpz.ModeExclusion
