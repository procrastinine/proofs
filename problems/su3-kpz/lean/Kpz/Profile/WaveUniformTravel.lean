import Kpz.Profile.WaveUniformOrigin
import Kpz.Profile.WaveUniformClassical
import Kpz.Headline.TracePerturb

/-!
# Finite lists with prescribed length

Repeating each width the indicated number of times gives a list
whose duration is exactly the requested translation length. The
second norm of its error can be made arbitrarily small while all
of its widths tend to zero.
-/

noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace Kpz.Profile.UniformColour.Certificate.Angular.RankOne

variable {Ω : Type*} [MeasurableSpace Ω] {D : Cut Ω} {F : Ω → ℝ × ℝ → ℂ}
  {n m : ℕ} {r : Fin m → ℝ} {k : Fin m → ℕ} {b t δ : ℝ}

def copies (b : ℝ) (hr : ∀ i, 0 < r i) (k : Fin m → ℕ) :=
  (List.ofFn (fun i => List.replicate (k i) (RowLabel.mk b (r i) (hr i)))).flatten

lemma copies_labels (hr : ∀ i, 0 < r i) (hu : ∀ i, r i ≤ δ)
    (a : RowLabel) (ha : a ∈ copies b hr k) : a.v = b ∧ a.r ≤ δ := by
  obtain ⟨L,hL,h⟩ := List.mem_flatten.mp ha
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hL
  rw [List.eq_of_mem_replicate h]
  exact ⟨rfl,hu i⟩

lemma copies_duration (hr : ∀ i, 0 < r i)
    (hk : (∑ i, (k i : ℝ)*r i^2) = ((n:ℝ)+1)*t) :
    duration n id (copies b hr k) = t := by
  simp only [duration,copies,List.map_flatten,List.map_ofFn,List.sum_flatten,Function.comp_def,
    List.map_replicate,List.sum_replicate,id_eq,List.sum_ofFn,nsmul_eq_mul,← mul_div_assoc]
  rw [← Finset.sum_div,hk,mul_div_cancel_left₀ _ (by positivity)]

omit [MeasurableSpace Ω] in
lemma copies_signal (hr : ∀ i, 0 < r i) (y : Ω) :
    signal F id (copies b hr k) y = ∏ i, F y (r i,b)^k i := by
  simp only [signal,copies,List.map_flatten,List.map_ofFn,List.prod_flatten,Function.comp_def,
    List.map_replicate,List.prod_replicate,id_eq,List.prod_ofFn]

omit [MeasurableSpace Ω] in
lemma signal_unit (hu : ∀ y z, ‖F y z‖ = 1) {ι : Type} (s : ι → RowLabel)
    (L : List ι) (y : Ω) : ‖signal F s L y‖ = 1 := by
  induction L with
  | nil => simp [signal]
  | cons i L ih =>
    change ‖F y _ * signal F s L y‖ = _
    rw [norm_mul,hu,ih,mul_one]

lemma signal_measurable (hf : ∀ z, Measurable (fun y => F y z))
    {ι : Type} (s : ι → RowLabel) (L : List ι) : Measurable (signal F s L) := by
  induction L with
  | nil => exact measurable_const
  | cons i L ih => exact (hf ((s i).r,(s i).v)).mul ih

def displacement (D : Cut Ω) (b t : ℝ) (y : Ω) := phase (t * D.p b y)

structure Travels (D : Cut Ω) (F : Ω → ℝ × ℝ → ℂ) (n : ℕ)
    (b t δ : ℝ) (A : List RowLabel) : Prop where
  fixed : ∀ i ∈ A, i.v = b ∧ i.r ≤ δ
  length : duration n id A = t
  finite : MemLp (signal F id A - displacement D b t) 2 D.ν
  bound : lpNorm (signal F id A - displacement D b t) 2 D.ν ≤ δ

theorem Origin.travels (h : Origin D F n) (hs : Stationary D F)
    (hm : ∀ b, Measurable (D.p b)) (hf : ∀ z, Measurable (fun y => F y z))
    (b : ℝ) (ht : 0 ≤ t) (hd : 0 < δ) :
    ∃ A, Travels D F n b t δ A := by
  rcases ht.eq_or_lt with rfl | ht
  · have he : signal F id [] - displacement D b 0 = 0 := by
      ext y
      simp [signal,displacement,phase]
    refine ⟨[],by simp,by simp [duration],?_,?_⟩
    · rw [he]
      exact MemLp.zero
    rw [he,lpNorm_zero]
    exact hd.le
  let ε := min (min δ 1) (δ^2)
  obtain ⟨m,r,k,hr,hk,hi,ha⟩ := h.move hs hm hf b ht (show 0 < ε by unfold ε; positivity)
    ((min_le_left _ _).trans (min_le_right _ _))
  let hp := fun i => (hr i).1
  let A := copies b hp k
  have hc : Measurable (displacement D b t) := by unfold displacement phase; fun_prop
  have hi' : MemLp (signal F id A - displacement D b t) 2 D.ν := by
    rw [memLp_two_iff_integrable_sq_norm ((signal_measurable hf _ _).sub hc).aestronglyMeasurable]
    simpa only [Pi.sub_apply,A,copies_signal,displacement] using hi
  refine ⟨A,copies_labels hp (fun i => (hr i).2.trans
    ((min_le_left _ _).trans (min_le_left _ _))),copies_duration hp hk,hi',?_⟩
  apply le_of_sq_le_sq _ hd.le
  rw [Clock.second_norm hi']
  simpa only [Pi.sub_apply,A,copies_signal,displacement] using ha.trans (min_le_right _ _)

lemma pack (A B : List RowLabel) :
    ∃ (m : ℕ) (s : Fin m → RowLabel) (L M : List (Fin m)),
      (L ++ M).Nodup ∧ L.map s = A ∧ M.map s = B ∧ (∀ i, s i ∈ A ++ B) ∧ ∀ i, i ∈ L ++ M := by
  let V := List.finRange (A++B).length
  refine ⟨(A++B).length,(A++B).get,V.take A.length,V.drop A.length,?_,?_,?_,?_,?_⟩
  · rw [List.take_append_drop]
    exact List.nodup_finRange _
  · rw [List.map_take,List.map_get_finRange]
    simp
  · rw [List.map_drop,List.map_get_finRange]
    simp
  · exact fun i => List.get_mem _ _
  intro i
  rw [List.take_append_drop]
  exact List.mem_finRange _

end Kpz.Profile.UniformColour.Certificate.Angular.RankOne
