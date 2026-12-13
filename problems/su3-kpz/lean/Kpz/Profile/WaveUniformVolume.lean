module

public import Kpz.Profile.WaveUniformSpectral
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-!
# Recovering each logarithmic singular value from volumes

Maximizing the compressed determinant over two compact balls gives
the product of the leading singular values. The successive
logarithmic differences are therefore continuous on the invertible
matrices, including at repeated singular values.
-/

@[expose] public section

noncomputable section

open Matrix Real Set Metric
open scoped Matrix.Norms.L2Operator

namespace Kpz.Profile.UniformColour.Certificate.Angular

variable {n k : ℕ} {g : ℕ → ℝ} {A : SquareMatrix n}

def unitFrames (k n : ℕ) :=
  closedBall (0 : Matrix (Fin k) (Fin n) ℂ) 1 ×ˢ closedBall (0 : Matrix (Fin n) (Fin k) ℂ) 1

def area (k : ℕ) (A : SquareMatrix n)
    (P : Matrix (Fin k) (Fin n) ℂ × Matrix (Fin n) (Fin k) ℂ) := ‖(P.1 * A * P.2).det‖

def volumeGain (k : ℕ) (A : SquareMatrix n) := sSup (area k A '' unitFrames k n)

lemma volumeGain_continuous (k n : ℕ) : Continuous (volumeGain (n := n) k) := by
  have hc : IsCompact (unitFrames k n) := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  apply hc.continuous_sSup (f := area k)
  exact ((continuous_snd.fst.matrix_mul continuous_fst).matrix_mul continuous_snd.snd).matrix_det.norm

lemma Singular.gain (h : Singular A g) (hk : k ≤ n) :
    volumeGain k A = exp (∑ i ∈ Finset.range k, g i) := by
  apply IsGreatest.csSup_eq
  constructor
  · obtain ⟨L,M,hl,hm,he⟩ := h.attained hk
    exact ⟨(L,M),⟨by simpa using hl,by simpa using hm⟩,he⟩
  rintro _ ⟨⟨L,M⟩,⟨hl,hm⟩,rfl⟩
  exact h.contract hk (by simpa using hl) (by simpa using hm)

lemma volumeGain_pos (h : A.det ≠ 0) (hk : k ≤ n) : 0 < volumeGain k A := by
  obtain ⟨g,hg⟩ := singular_of_invertible h
  rw [hg.gain hk]
  exact Real.exp_pos _

def logarithms (A : SquareMatrix n) (i : ℕ) : ℝ :=
  log (volumeGain (i+1) A) - log (volumeGain i A)

lemma Singular.logarithms_eq (h : Singular A g) {i : ℕ} (hi : i < n) : logarithms A i = g i := by
  rw [logarithms,h.gain hi,h.gain hi.le,Real.log_exp,Real.log_exp,Finset.sum_range_succ]
  ring

lemma canonical (h : A.det ≠ 0) : Singular A (logarithms A) := by
  obtain ⟨g,hg⟩ := singular_of_invertible h
  have he : stretches n (logarithms A) = stretches n g := by
    unfold stretches
    congr 1
    funext i
    rw [hg.logarithms_eq i.isLt]
  refine ⟨?_,by rw [he]; exact hg.factors⟩
  intro i hi j hj hij
  rw [hg.logarithms_eq (mem_Iio.mp hi),hg.logarithms_eq (mem_Iio.mp hj)]
  exact hg.sorted hi hj hij

lemma logarithms_continuousOn {X : Type*} [TopologicalSpace X]
    {W : X → SquareMatrix n} {S : Set X} (hc : ContinuousOn W S)
    (hd : ∀ z ∈ S, (W z).det ≠ 0) {i : ℕ} (hi : i < n) :
    ContinuousOn (fun z => logarithms (W z) i) S :=
  (((volumeGain_continuous (i+1) n).comp_continuousOn hc).log
    fun z hz => (volumeGain_pos (hd z hz) hi).ne').sub
      (((volumeGain_continuous i n).comp_continuousOn hc).log
        fun z hz => (volumeGain_pos (hd z hz) hi.le).ne')

lemma entries_measurable {X : Type*} [MeasurableSpace X]
    {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {W : X → SquareMatrix n} (hm : ∀ i j, Measurable (fun x => W x i j))
    {F : SquareMatrix n → Y} (hc : Continuous F) :
    Measurable (fun x => F (W x)) := by
  let lift := fun y : Fin n → Fin n → ℂ => Matrix.of y
  have hl : Continuous lift :=
    continuous_matrix fun i j => (continuous_apply j).comp (continuous_apply i)
  have hw : Measurable (fun x => fun i j => W x i j) :=
    Measurable.of_eval fun i => Measurable.of_eval fun j => hm i j
  exact (hc.comp hl).measurable.comp hw

lemma logarithms_measurable {X : Type*} [MeasurableSpace X]
    {W : X → SquareMatrix n} (hm : ∀ i j, Measurable (fun x => W x i j)) (k : ℕ) :
    Measurable (fun x => logarithms (W x) k) := by
  have hg (r : ℕ) : Measurable (fun x => volumeGain r (W x)) :=
    entries_measurable hm (volumeGain_continuous r n)
  exact (hg _).log.sub (hg _).log

end Kpz.Profile.UniformColour.Certificate.Angular
