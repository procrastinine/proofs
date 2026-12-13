import Kpz.Headline.TraceAffine
import Kpz.Headline.TracePerturb
import Kpz.Profile.WaveUniformBoard
import Kpz.Profile.WaveUniformFixed

/-!
# Repeated spectral coordinates

A small common perturbation separates the finitely many rapidities.
Continuity in mean square at each individual rapidity then extends the
affine covariance to any finite pair of products, including powers.
-/

noncomputable section

open Set Real Filter MeasureTheory
open scoped Topology

namespace Kpz.Profile.UniformColour.Certificate.Angular.RankOne

open Kpz.Headline.Static Kpz.Profile.Scatter

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {F : Ω → ℝ × ℝ → ℂ}
  {m n : ℕ} {Q : SquareMatrix n} {c : ℝ}

private structure Stable (μ : Measure Ω) (f : ℝ → Ω → ℂ) : Prop where
  measurable : ∀ e, Measurable (f e)
  finite : ∀ e, MemLp (f e-f 0) 2 μ
  small : Tendsto (fun e => lpNorm (f e-f 0) 2 μ) (𝓝 0) (𝓝 0)

private lemma stable_of_distance {f : ℝ → Ω → ℂ} (hm : ∀ e, Measurable (f e))
    (hi : ∀ e, Integrable (fun y => ‖f e y-f 0 y‖^2) μ)
    (ht : Tendsto (fun e => ∫ y, ‖f e y-f 0 y‖^2 ∂μ) (𝓝 0) (𝓝 0)) :
    Stable μ f := by
  have hf (e : ℝ) : MemLp (f e-f 0) 2 μ :=
    (memLp_two_iff_integrable_sq_norm ((hm e).sub (hm 0)).aestronglyMeasurable).mpr (hi e)
  refine ⟨hm,hf,?_⟩
  have h := ht.sqrt
  rw [Real.sqrt_zero] at h
  refine h.congr' (.of_forall fun e => ?_)
  change √(∫ x, ‖(f e-f 0) x‖^2 ∂μ) = _
  rw [← Clock.second_norm (hf e),Real.sqrt_sq lpNorm_nonneg]

private lemma Stable.sub {f g : ℝ → Ω → ℂ} (hf : Stable μ f) (hg : Stable μ g) :
    Stable μ (fun e => f e-g e) := by
  have he (e : ℝ) : f e-g e-(f 0-g 0) = f e-f 0-(g e-g 0) := by abel
  refine ⟨fun e => (hf.measurable e).sub (hg.measurable e),
    fun e => (he e).symm ▸ (hf.finite e).sub (hg.finite e),?_⟩
  have ht := hf.small.add hg.small
  rw [add_zero] at ht
  refine squeeze_zero (fun _ => lpNorm_nonneg) (fun e => ?_) ht
  rw [he]
  exact lpNorm_sub_le (hf.finite e) (by norm_num)

private lemma Stable.mass {f : ℝ → Ω → ℂ} (hf : Stable μ f)
    (hi : ∀ᶠ e in 𝓝[>] (0:ℝ), Integrable (fun y => ‖f e y‖^2) μ) :
    Integrable (fun y => ‖f 0 y‖^2) μ ∧
    Tendsto (fun e => ∫ y, ‖f e y‖^2 ∂μ) (𝓝[>] 0) (𝓝 (∫ y, ‖f 0 y‖^2 ∂μ)) := by
  obtain ⟨e,he⟩ := hi.exists
  have h₀ : MemLp (f 0) 2 μ := by
    have hm := (memLp_two_iff_integrable_sq_norm
      (hf.measurable e).aestronglyMeasurable).mpr he
    simpa using hm.sub (hf.finite e)
  have hall (δ : ℝ) : MemLp (f δ) 2 μ := by simpa using (hf.finite δ).add h₀
  refine ⟨(memLp_two_iff_integrable_sq_norm h₀.aestronglyMeasurable).mp h₀,?_⟩
  have ht : Tendsto (fun e => lpNorm (f e) 2 μ) (𝓝 0) (𝓝 (lpNorm (f 0) 2 μ)) := by
    refine tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg)
      (fun δ => ?_) hf.small)
    rw [Real.dist_eq,abs_le]
    have h₁ := lpNorm_le_lpNorm_add_lpNorm_sub (f := f 0) (hall δ) (by norm_num)
    have h₂ := lpNorm_le_lpNorm_add_lpNorm_sub' (f := f δ) h₀ (by norm_num)
    constructor <;> linarith
  simp_rw [← Clock.second_norm (hall _)]
  exact (ht.pow 2).mono_left nhdsWithin_le_nhds

private def displaced (s : Fin m → RowLabel) (e : ℝ) (i : Fin m) : RowLabel :=
  ⟨Kpz.Headline.Static.moved (fun j => (s j).v) e i,(s i).r,(s i).positive⟩

private lemma displaced_zero (s : Fin m → RowLabel) : displaced s 0 = s := by
  funext i
  simp [displaced,Kpz.Headline.Static.moved]

private lemma Regular.perturb (h : Regular μ F) (s : Fin m → RowLabel) (L : List (Fin m))
    (hc : 0 < c) (b : ℝ) (hw : ∀ i, c*(s i).r ≤ 1) :
    Stable μ (fun e => signal (moved c b F) (displaced s e) L) := by
  let X := fun y i v => F y (c*(s i).r,c*v+b)
  let u := fun i => (s i).v
  have hm (i : Fin m) (v : ℝ) : Measurable (fun y => X y i v) := h.measurable _
  have hr (i : Fin m) : c*(s i).r ∈ Ioc (0:ℝ) 1 := ⟨mul_pos hc (s i).positive,hw i⟩
  have he := perturbed_continuous μ X u L (fun y i v => h.unit _ _) hm
    (fun i v => (h.continuous _ (hr i) (c*u i+b)).1 (c*v+b))
    (fun i => ((h.continuous _ (hr i) (c*u i+b)).2).comp
      ((continuous_const.mul continuous_id).add continuous_const |>.tendsto (u i)))
  exact stable_of_distance (f := perturbed X u L) (perturbed_measurable hm u L) he.1 he.2

private lemma Regular.perturb_plain (h : Regular μ F)
    (s : Fin m → RowLabel) (L : List (Fin m)) (hw : ∀ i, (s i).r ≤ 1) :
    Stable μ (fun e => signal F (displaced s e) L) := by
  have he : moved 1 0 F = F := by
    funext y z
    simp [moved]
  simpa only [he] using h.perturb s L zero_lt_one 0 (by simpa using hw)

variable [NeZero n]

theorem Classical.compare (h : Classical μ F Q) (hr : Regular μ F)
    {s : Fin m → RowLabel} {L M : List (Fin m)} (hn : (L ++ M).Nodup)
    (hw : ∀ i, (s i).r ≤ 1) (hc : 0 < c) (b : ℝ) (hw' : ∀ i, c*(s i).r ≤ 1) :
    Integrable (fun y => ‖signal F s L y - signal F s M y‖^2) μ ∧
    Integrable (fun y => ‖signal (moved c b F) s L y - signal (moved c b F) s M y‖^2) μ ∧
    (∫ y, ‖signal (moved c b F) s L y - signal (moved c b F) s M y‖^2 ∂μ) =
      c^2 * ∫ y, ‖signal F s L y - signal F s M y‖^2 ∂μ := by
  have hE := (moved_injective (fun j => (s j).v)).mono fun e he =>
    h.affine (s := displaced s e) hn he hw hc b hw'
  obtain ⟨hi,ht⟩ := ((hr.perturb_plain s L hw).sub
    (hr.perturb_plain s M hw)).mass (hE.mono fun _ h => h.1)
  obtain ⟨hi',ht'⟩ := ((hr.perturb s L hc b hw').sub
    (hr.perturb s M hc b hw')).mass (hE.mono fun _ h => h.2.1)
  have he := tendsto_nhds_unique ht'
    ((ht.const_mul (c^2)).congr' (hE.mono fun _ h => h.2.2.symm))
  rw [displaced_zero] at hi hi' he
  exact ⟨hi,hi',he⟩

private lemma append_nodup (l m : ℕ) :
    ((List.ofFn (Fin.castAdd m : Fin l → Fin (l+m))) ++
      List.ofFn (Fin.natAdd l : Fin m → Fin (l+m))).Nodup := by
  have h : List.ofFn (id : Fin (l+m) → _) =
      List.ofFn (Fin.castAdd m : Fin l → Fin (l+m)) ++
        List.ofFn (Fin.natAdd l : Fin m → Fin (l+m)) := by
    rw [List.ofFn_add]
    rfl
  rw [← h]
  exact List.nodup_finRange _

/-- The lists may now contain any repetitions. -/
theorem Classical.lists {ι : Type} (h : Classical μ F Q) (hr : Regular μ F)
    {s : ι → RowLabel} (L M : List ι) (hw : ∀ i, (s i).r ≤ 1)
    (hc : 0 < c) (b : ℝ) (hw' : ∀ i, c*(s i).r ≤ 1) :
    Integrable (fun y => ‖signal F s L y - signal F s M y‖^2) μ ∧
    Integrable (fun y => ‖signal (moved c b F) s L y - signal (moved c b F) s M y‖^2) μ ∧
    (∫ y, ‖signal (moved c b F) s L y - signal (moved c b F) s M y‖^2 ∂μ) =
      c^2 * ∫ y, ‖signal F s L y - signal F s M y‖^2 ∂μ := by
  let f := Fin.append L.get M.get
  let A := List.ofFn (Fin.castAdd M.length : Fin L.length → Fin (L.length+M.length))
  let B := List.ofFn (Fin.natAdd L.length : Fin M.length → Fin (L.length+M.length))
  have he := h.compare hr (s := s ∘ f) (append_nodup L.length M.length)
    (fun i => hw (f i)) hc b (fun i => hw' (f i))
  have hl (G : Ω → ℝ × ℝ → ℂ) : signal G (s ∘ f) A = signal G s L := by
    funext y
    simp only [signal,A,List.map_ofFn,Function.comp_def,f,Fin.append_left]
    conv_rhs => rw [← List.ofFn_get L,List.map_ofFn]
    rfl
  have hm (G : Ω → ℝ × ℝ → ℂ) : signal G (s ∘ f) B = signal G s M := by
    funext y
    simp only [signal,B,List.map_ofFn,Function.comp_def,f,Fin.append_right]
    conv_rhs => rw [← List.ofFn_get M,List.map_ofFn]
    rfl
  dsimp only [A] at hl
  dsimp only [B] at hm
  simp only [hl,hm] at he
  exact he

end Kpz.Profile.UniformColour.Certificate.Angular.RankOne
