import Kpz.Profile.WaveUniformPassage

/-!
# Realizing a finite square by row phases

Start from four finite spatial readings. Repeat the first two
on the axes of a square and reserve the other two for the ends.
After assigning distinct labels, a single small perturbation
works simultaneously on every piece.
-/

noncomputable section

open Matrix Real MeasureTheory Kpz.Profile.Scatter
open scoped Matrix.Norms.L2Operator

namespace Kpz.Profile.UniformColour.Certificate.Angular.RankOne

open Square.Rotation Groups

variable {n m : ℕ} [NeZero n] {Ω : Type*} [MeasurableSpace Ω] {D : Cut Ω}
  {F : Ω → ℝ × ℝ → ℂ} {Q : SquareMatrix n} {s : Fin m → RowLabel} {L M : List (Fin m)}
  {δ ε a b h t u R q l : ℝ}

open Filter Kpz.Headline.Static
open scoped Topology

variable {k r : ℕ} {v : ℝ}

structure Panel (D : Cut Ω) (F : Ω → ℝ × ℝ → ℂ) (n k : ℕ) (h v t u δ : ℝ) where
  count : ℕ
  s : Fin count → RowLabel
  A : ℕ → List (Fin count)
  B : ℕ → List (Fin count)
  L : List (Fin count)
  M : List (Fin count)
  distinct : ((L++M)++corner A B k k).Nodup
  injective : Function.Injective fun i => (s i).v
  width : ∀ i, (s i).r ≤ δ
  speed : ∀ i, |(s i).v| ≤ v+δ
  along : ∀ i < k, Passage D F n s (A i) h t δ (δ+δ)
  across : ∀ i < k, Passage D F n s (B i) 0 t δ (δ+δ)
  lastA : Passage D F n s L h u δ (δ+δ)
  lastB : Passage D F n s M v u δ (δ+δ)

omit [NeZero n] in
lemma Travels.repeated {X : List RowLabel} (hX : Travels D F n a t δ X)
    (A : ℕ → List (Fin m)) (hA : ∀ i < k, (A i).map s = X) (hf : Regular D.ν F)
    (hw : ∀ i, (s i).r ≤ 1) (hd : 0 < δ) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ i < k, Passage D F n (shifted s e) (A i) a t δ (δ+δ) := by
  have hh : ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ i : Fin k,
      Passage D F n (shifted s e) (A i) a t δ (δ+δ) :=
    eventually_all.mpr fun i => hX.perturb hf hw (hA i i.isLt) hd
  exact hh.mono fun _ he i hi => he ⟨i,hi⟩

omit [NeZero n] in
lemma Travels.fixed_many {X : List RowLabel} (hX : Travels D F n a t δ X)
    (x : RowLabel) (hx : x ∈ (List.replicate k X).flatten) : x.v = a ∧ x.r ≤ δ := by
  obtain ⟨Y,hy,hxy⟩ := List.mem_flatten.mp hx
  rw [(List.mem_replicate.mp hy).2] at hxy
  exact hX.fixed x hxy

omit [NeZero n] in
theorem Origin.panel (ho : Origin D F n) (hs : Stationary D F)
    (hf : Regular D.ν F) (hp : ∀ a, Measurable (D.p a)) (k : ℕ)
    (hh : 0 ≤ h) (hv : h ≤ v) (ht : 0 ≤ t) (hu : 0 ≤ u) (hd : 0 < δ) (hd' : δ ≤ 1) :
    Nonempty (Panel D F n k h v t u δ) := by
  obtain ⟨X,hX⟩ := ho.travels hs hp hf.measurable h ht hd
  obtain ⟨Y,hY⟩ := ho.travels hs hp hf.measurable 0 ht hd
  obtain ⟨J,hJ⟩ := ho.travels hs hp hf.measurable h hu hd
  obtain ⟨K,hK⟩ := ho.travels hs hp hf.measurable v hu hd
  obtain ⟨m,s,L₀,M₀,hn,hL₀,hM₀,hc,_⟩ :=
    pack (J++K) ((List.replicate k X).flatten ++ (List.replicate k Y).flatten)
  obtain ⟨L,M,rfl,hL,hM⟩ := List.map_eq_append_iff.mp hL₀
  obtain ⟨A₀,B₀,rfl,hA₀,hB₀⟩ := List.map_eq_append_iff.mp hM₀
  obtain ⟨A,rfl,hA⟩ := split_steps hA₀
  obtain ⟨B,rfl,hB⟩ := split_steps hB₀
  have ha i : |(s i).v| ≤ v ∧ (s i).r ≤ δ := by
    have h₀ := hc i
    simp only [List.mem_append] at h₀
    rcases h₀ with (h₁|h₂)|(h₃|h₄)
    · exact ⟨by rw [(hJ.fixed _ h₁).1,abs_of_nonneg hh]; exact hv,(hJ.fixed _ h₁).2⟩
    · exact ⟨by rw [(hK.fixed _ h₂).1,abs_of_nonneg (hh.trans hv)],(hK.fixed _ h₂).2⟩
    · exact ⟨by rw [(hX.fixed_many _ h₃).1,abs_of_nonneg hh]; exact hv,(hX.fixed_many _ h₃).2⟩
    · exact ⟨by rw [(hY.fixed_many _ h₄).1,abs_zero]; exact hh.trans hv,(hY.fixed_many _ h₄).2⟩
  have hw i := (ha i).2.trans hd'
  have hv' : ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ i, |(shifted s e i).v| ≤ v+δ := by
    refine eventually_all.mpr fun i => ?_
    have hu := (moved_tendsto (fun j => (s j).v) i).abs
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds
      (hu.eventually (gt_mem_nhds (show |(s i).v| < v+δ by linarith only [(ha i).1,hd])))]
      with e he
    exact he.le
  obtain ⟨e,he,hi,hu₁,hu₂,ht₁,ht₂⟩ := (hv'.and
    ((moved_injective (fun i => (s i).v)).and
      ((hJ.perturb hf hw hL hd).and ((hK.perturb hf hw hM hd).and
        ((hX.repeated A hA hf hw hd).and (hY.repeated B hB hf hw hd)))))).exists
  exact ⟨⟨m,shifted s e,A,B,L,M,hn,hi,fun i => (ha i).2,he,ht₁,ht₂,hu₁,hu₂⟩⟩

namespace Panel

omit [NeZero n] in
theorem used (P : Panel D F n k h v t u δ) (hr : r ≤ k) :
    ((P.L++steps P.A r)++(P.M++steps P.B r)).Nodup := by
  obtain ⟨C,hC⟩ := corner_tail P.A P.B hr hr
  have he := (hC.append_left (P.L++P.M)).nodup P.distinct
  have hg : ((P.L++P.M)++corner P.A P.B r r).Nodup := by
    have hh := (List.perm_append_comm_assoc _ _ _).nodup he
    exact hh.of_append_right
  simp only [corner,List.append_assoc] at hg ⊢
  exact ((List.perm_append_comm_assoc _ _ _).append_left P.L).nodup hg

end Panel

end Kpz.Profile.UniformColour.Certificate.Angular.RankOne
