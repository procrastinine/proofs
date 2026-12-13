import Kpz.Headline.TraceTransfer

/-!
# Simultaneous translations and dilations of the reconstructed momenta

A second family of positive products can be used for each dilation.
Translations move the agreement of the two readouts at the origin to
every fixed rapidity. This identifies the two-point laws, without a
pointwise action of the affine group on the sample space.
-/

noncomputable section

open Set Real Filter MeasureTheory
open scoped Topology ComplexConjugate ENNReal

namespace Kpz.Profile.UniformColour.Certificate.Angular.RankOne

open Kpz.Headline.Static.Torus Kpz.Profile.Scatter

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {F : Ω → ℝ × ℝ → ℂ}
  {n : ℕ} [NeZero n] {Q : SquareMatrix n} {c b : ℝ} {ι : Type}

open Spatial

variable {D : Cut Ω}

def Generated (D : Cut Ω) (F : Ω → ℝ × ℝ → ℂ) : Prop :=
  ∃ A : Spatial.Sequence, (∀ i, A.width i ≤ 1) ∧ ∀ b, A.read F b =ᵐ[D.ν] D.p b

def Scalable (D : Cut Ω) (F : Ω → ℝ × ℝ → ℂ) : Prop :=
  ∀ (c : ℝ) (hc : 0 < c), ∃ A : Spatial.Sequence,
    (∀ i, A.width i ≤ 1) ∧ (∀ i, c*A.width i ≤ 1) ∧
    A.read F 0 =ᵐ[D.ν] D.p 0 ∧
    (A.scale hc).read F 0 =ᵐ[D.ν] fun y => c^2*D.p 0 y

namespace Source

variable (h : Source D F Q)
include h

theorem move_relation (A B : Spatial.Sequence) (ha : ∀ i, A.width i ≤ 1)
    (hb : ∀ i, B.width i ≤ 1) (x : ℝ)
    (h₀ : B.read F 0 =ᵐ[D.ν] fun y => x*A.read F 0 y) (b : ℝ) :
    B.read F b =ᵐ[D.ν] fun y => x*A.read F b y := by
  have he := h.read_shift A ha (s := B.labels 0) hb b
  let E := {z : ℝ × (B.Index → ℂ) | B.limit z.2 = x*z.1}
  have hE : MeasurableSet E := measurableSet_eq_fun
    (B.measurable_limit.comp measurable_snd) (measurable_fst.const_mul x)
  have hm : Measurable (fun y => (A.read F b y,signs (moved 1 b F) (B.labels 0) y)) :=
    (A.read_measurable h.regular.measurable _).prodMk
      (signs_measurable (fun _ => h.regular.measurable _) _)
  have hm₀ : Measurable (fun y => (A.read F 0 y,signs F (B.labels 0) y)) :=
    (A.read_measurable h.regular.measurable _).prodMk (signs_measurable h.regular.measurable _)
  have hs : ∀ᵐ z ∂D.ν.map (fun y => (A.read F b y,signs (moved 1 b F) (B.labels 0) y)), z ∈ E := by
    rw [he]
    exact (ae_map_iff hm₀.aemeasurable hE).mpr h₀
  filter_upwards [(ae_map_iff hm.aemeasurable hE).mp hs] with y hy
  have he' : signs (moved 1 b F) (B.labels 0) y = signs F (B.labels b) y := by
    funext i
    simp [signs,moved,Sequence.labels]
  change B.limit (signs (moved 1 b F) (B.labels 0) y) = x*A.read F b y at hy
  rw [he'] at hy
  exact hy

theorem read_at (hg : Generated D F) (B : Spatial.Sequence)
    (hb : ∀ i, B.width i ≤ 1) (x : ℝ)
    (h₀ : B.read F 0 =ᵐ[D.ν] fun y => x*D.p 0 y) (b : ℝ) :
    B.read F b =ᵐ[D.ν] fun y => x*D.p b y := by
  obtain ⟨A,ha,he⟩ := hg
  have hv : B.read F 0 =ᵐ[D.ν] fun y => x*A.read F 0 y := by
    filter_upwards [h₀,he 0] with y h₀' hy
    rw [h₀',hy]
  filter_upwards [h.move_relation A B ha hb x hv b,he b] with y h₁ hy
  rw [h₁,hy]

theorem stationary (hg : Generated D F) : Stationary D F := by
  obtain ⟨A,ha,he⟩ := hg
  intro b m r hr
  let s : Fin m → RowLabel := fun i => ⟨0,r i,(hr i).1⟩
  have ht := h.read_shift A ha (s := s) (fun i => (hr i).2) b
  refine Eq.trans (Measure.map_congr ?_) (ht.trans (Measure.map_congr ?_))
  · filter_upwards [he b] with y hy
    rw [hy]
    congr 1
    funext i
    simp [s,signs,moved]
  filter_upwards [he 0] with y hy
  rw [hy]
  rfl

theorem read_pair (A : Spatial.Sequence) (ha : ∀ i, A.width i ≤ 1)
    (hc : 0 < c) (ha' : ∀ i, c*A.width i ≤ 1) (b u : ℝ) :
    D.ν.map (fun y => ((A.scale hc).read F b y,(A.scale hc).read F (b+c*u) y)) =
    ENNReal.ofReal (c^2) • D.ν.map (fun y => (A.read F 0 y,A.read F u y)) := by
  let s := Sum.elim (A.labels 0) (A.labels u)
  have hw : ∀ i, (s i).r ≤ 1 := by rintro (i|i) <;> exact ha i
  have hw' : ∀ i, c*(s i).r ≤ 1 := by rintro (i|i) <;> exact ha' i
  let G := fun z : A.Index ⊕ A.Index → ℂ =>
    (A.limit (fun j => z (.inl j)),A.limit (fun j => z (.inr j)))
  have hm : Measurable G :=
    (A.measurable_limit.comp (Measurable.of_eval fun _ => measurable_pi_apply _)).prodMk
      (A.measurable_limit.comp (Measurable.of_eval fun _ => measurable_pi_apply _))
  have he := congrArg (Measure.map G) (h.transform hw hc b hw')
  have hf : ∀ z, Measurable (fun y => moved c b F y z) := fun _ => h.regular.measurable _
  rw [Measure.map_smul _ hm.aemeasurable,Measure.map_map hm (signs_measurable hf s),
    Measure.map_map hm (signs_measurable h.regular.measurable s)] at he
  have hc' : G ∘ signs (moved c b F) s =
      fun y => ((A.scale hc).read F b y,(A.scale hc).read F (b+c*u) y) := by
    funext y
    refine Prod.ext (A.reads b y hc) ?_
    change A.limit (fun j => moved c b F y (A.width j,u)) =
      (A.scale hc).read F (b+c*u) y
    rw [add_comm b]
    rfl
  rw [hc'] at he
  exact he

theorem scale (hg : Generated D F) (hs : Scalable D F) : ScaleLaw D := by
  intro c b u hc _ _
  obtain ⟨A,ha,ha',h₀,h₀'⟩ := hs c hc
  have hl := h.read_at hg (A.scale hc) ha' (c^2) h₀'
  have hr := h.read_at hg A ha 1 (by simpa using h₀)
  refine Eq.trans (Measure.map_congr ?_) ((h.read_pair A ha hc ha' b u).trans ?_)
  · filter_upwards [hl b,hl (b+c*u)] with y hy hz
    rw [hy,hz]
  congr 1
  apply Measure.map_congr
  filter_upwards [hr 0,hr u] with y hy hz
  simp [hy,hz]

theorem extend :
    ∃ E : Cut Ω, E.ν = D.ν ∧ E.p 0 = D.p 0 ∧ (∀ b, Measurable (E.p b)) ∧
      Source E F Q ∧ Generated E F := by
  obtain ⟨A,ha,h₀⟩ := h.origin.sequence h.regular h.measurable zero_lt_one
  let E : Cut Ω := ⟨D.ν,fun b => if b = 0 then D.p 0 else A.read F b,D.ω⟩
  have he : E.p 0 = D.p 0 := ite_eq_left rfl
  refine ⟨E,rfl,he,?_,?_,A,ha,?_⟩
  · intro b
    by_cases hb : b = 0
    · rw [hb,he]
      exact h.measurable
    change Measurable (if b = 0 then _ else _)
    rw [ite_eq_right hb]
    exact A.read_measurable h.regular.measurable _
  · refine ⟨h.regular,h.classical,h.symmetric,?_,by rw [he]; exact h.measurable,
      by rw [he]; exact h.nonzero⟩
    unfold Origin
    rw [he]
    exact h.origin
  · intro b
    by_cases hb : b = 0
    · rw [hb,he]
      exact h₀
    change A.read F b =ᵐ[D.ν] (if b = 0 then _ else _)
    rw [ite_eq_right hb]

end Source

end Kpz.Profile.UniformColour.Certificate.Angular.RankOne
