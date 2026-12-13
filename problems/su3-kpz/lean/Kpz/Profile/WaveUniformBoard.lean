import Kpz.Profile.WaveUniformTravel

/-!
# Rectangles with distinct rapidities

A common small perturbation separates the rapidities of two lists,
even if individual widths and rapidities were repeated. It leaves
the durations fixed and changes both signals by a small amount in
second norm.
-/

noncomputable section

open MeasureTheory Filter Set Kpz.Profile.Scatter Kpz.Headline.Static
open scoped Topology

namespace Kpz.Profile.UniformColour.Certificate.Angular.RankOne

variable {Ω : Type*} [MeasurableSpace Ω] {F : Ω → ℝ × ℝ → ℂ} {μ : Measure Ω}
  {δ : ℝ} {m : ℕ}

structure Regular (μ : Measure Ω) (F : Ω → ℝ × ℝ → ℂ) : Prop where
  unit : ∀ y z, ‖F y z‖ = 1
  measurable : ∀ z, Measurable (fun y => F y z)
  continuous : ∀ r ∈ Ioc (0:ℝ) 1, ∀ v : ℝ,
    (∀ b, Integrable (fun y => ‖F y (r,b)-F y (r,v)‖^2) μ) ∧
    Tendsto (fun b => ∫ y, ‖F y (r,b)-F y (r,v)‖^2 ∂μ) (𝓝 v) (𝓝 0)

structure Close (μ : Measure Ω) (f g : Ω → ℂ) (δ : ℝ) : Prop where
  finite : MemLp (f-g) 2 μ
  bound : lpNorm (f-g) 2 μ ≤ δ

lemma Close.trans {f g h : Ω → ℂ} {ρ : ℝ} (ha : Close μ f g δ) (hb : Close μ g h ρ) :
    Close μ f h (δ + ρ) := by
  have h : f-h = f-g+(g-h) := by abel
  constructor <;> rw [h]
  · exact ha.finite.add hb.finite
  exact (lpNorm_add_le ha.finite (by norm_num)).trans (add_le_add ha.bound hb.bound)

def shifted (s : Fin m → RowLabel) (e : ℝ) (i : Fin m) : RowLabel :=
  ⟨moved (fun j => (s j).v) e i,(s i).r,(s i).positive⟩

lemma Regular.shift (h : Regular μ F) (s : Fin m → RowLabel) (L : List (Fin m))
    (hs : ∀ i, (s i).r ≤ 1) (hd : 0 < δ) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), Close μ (signal F (shifted s e) L) (signal F s L) δ := by
  let G := fun y i b => F y ((s i).r,b)
  let u := fun i => (s i).v
  have hi i := h.continuous _ ⟨(s i).positive,hs i⟩ (u i)
  have ht := perturbed_continuous μ G u L (fun _ _ _ => h.unit _ _)
    (fun _ _ => h.measurable _) (fun i => (hi i).1) (fun i => (hi i).2)
  have he : perturbed G u L 0 = signal F s L := by
    funext y
    simp [perturbed,signal,G,u,moved]
  change (∀ e, Integrable (fun y => ‖signal F (shifted s e) L y - perturbed G u L 0 y‖^2) μ) ∧
    Tendsto (fun e => ∫ y, ‖signal F (shifted s e) L y - perturbed G u L 0 y‖^2 ∂μ)
      (𝓝 0) (𝓝 0) at ht
  rw [he] at ht
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds
      (ht.2.eventually (gt_mem_nhds (show 0 < δ^2 by positivity)))] with e ha
  have hm := (signal_measurable h.measurable (shifted s e) L).sub
    (signal_measurable h.measurable s L)
  have hf := (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mpr (ht.1 e)
  exact ⟨hf,le_of_sq_le_sq ((Clock.second_norm hf).trans_le ha.le) hd.le⟩

structure Board (n : ℕ) [NeZero n] where
  count : ℕ
  s : Fin count → RowLabel
  L : List (Fin count)
  M : List (Fin count)
  rect : Rectangle n s L M
  injective : Function.Injective (fun i => (s i).v)
  widths : ∀ i, (s i).r ≤ 1
  covers : ∀ i, i ∈ L ++ M

variable {n : ℕ} [NeZero n]

structure Places (μ : Measure Ω) (F : Ω → ℝ × ℝ → ℂ)
    (P : Board n) (A B : List RowLabel) (δ : ℝ) where
  original : Fin P.count → RowLabel
  covers : ∀ i, original i ∈ A ++ B
  left : P.L.map original = A
  right : P.M.map original = B
  width : ∀ i, (P.s i).r = (original i).r
  rapidity : ∀ i, |(P.s i).v - (original i).v| ≤ δ
  front : Close μ (signal F P.s P.L) (signal F id A) δ
  side : Close μ (signal F P.s P.M) (signal F id B) δ

theorem Regular.places (h : Regular μ F) (n : ℕ) [NeZero n] (A B : List RowLabel)
    (hw : ∀ i ∈ A ++ B, i.r ≤ 1) (hd : 0 < δ) :
    ∃ P : Board n, Nonempty (Places μ F P A B δ) := by
  obtain ⟨m,s,L,M,hn,h₁,h₂,h₃,h₄⟩ := pack A B
  have hu i := hw _ (h₃ i)
  have ht : ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ i, |(shifted s e i).v-(s i).v| ≤ δ := by
    refine eventually_all.mpr (fun i => ?_)
    have h₀ := (moved_tendsto (fun j => (s j).v) i).sub_const (s i).v
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds
      (h₀.abs.eventually (gt_mem_nhds (show |(s i).v - (s i).v| < δ by simpa)))] with e he
    exact he.le
  obtain ⟨e,he,hi,hL,hM⟩ := (ht.and ((moved_injective (fun i => (s i).v)).and
    ((h.shift s L hu hd).and (h.shift s M hu hd)))).exists
  have hv : ∀ i ∈ L, ∀ j ∈ M, (shifted s e i).v ≠ (shifted s e j).v :=
    fun i h₁ j h₂ hij => (List.nodup_append.mp hn).2.2 i h₁ j h₂ (hi hij)
  obtain ⟨R⟩ := Rectangle.exists_of_separated n hn hv
  have hp (I : List (Fin m)) : signal F id (I.map s) = signal F s I := by
    funext y
    simp [signal,Function.comp_def]
  let P : Board n := ⟨m,shifted s e,L,M,R,hi,hu,h₄⟩
  refine ⟨P,⟨s,h₃,h₁,h₂,fun _ => rfl,he,?_,?_⟩⟩
  · rw [← h₁,hp]
    exact hL
  rw [← h₂,hp]
  exact hM

end Kpz.Profile.UniformColour.Certificate.Angular.RankOne
