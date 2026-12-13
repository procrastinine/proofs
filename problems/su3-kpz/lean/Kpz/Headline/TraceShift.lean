import Kpz.Headline.TraceDiscreteTime

/-!
# Translating the finite-list identities

A common rapidity shift preserves the plane costs because the
refactorization is unchanged. The momentum coordinates were read
from the rank-one phases, so their joint law with every finite
rank-one word translates by the same amount.
-/

noncomputable section

open Real Matrix Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ComplexConjugate NNReal ProbabilityTheory

namespace Kpz.Headline.Static

open Kpz.Profile Kpz.Profile.Cut Kpz.Profile.Scatter Kpz.Profile.Scatter.Cell
open Kpz.Profile.UniformColour Kpz.Profile.UniformColour.Certificate
open Kpz.Profile.UniformColour.Certificate.Clock Kpz.Profile.UniformColour.Certificate.Clock.Data
open Kpz.Profile.Gauge Kpz.LaxFamily Angular.RankOne

variable {Ω X Y : Type*} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
  [Nonempty X] {D : Cut Ω} {d : ℕ} [NeZero d] [NeZero (d-1)]
  {Q q : Matrix (Fin d) (Fin d) ℂ}
  {F : Ω → Fin (d-1) → ℝ × ℝ → ℂ} {u : SignedLaw X}
  {A P T : Ω → ℝ} {κ : Kernel ℝ Y} [IsMarkovKernel κ]
  {n : ℕ} {S : Setting n d} {hS : IsDefiningSU S}
  {J : JointRows hS q Q κ}


variable {G : Ω → Fin (d-1) → ℝ × ℝ → ℂ}

omit [NeZero (d-1)] in
theorem Isometry.translate (h : Isometry D F Q) (b : ℝ) :
    Isometry (Static.translate D b) (shiftedField F b) Q := by
  intro m a r L M hn hi hr
  let s : Fin m → RowLabel := fun i => ⟨(r i).v+b,(r i).r,(r i).positive⟩
  have hj : Function.Injective (fun i => (s i).v) := fun _ _ he =>
    hi (add_right_cancel he)
  obtain ⟨h₁,h₂⟩ := h m a s L M hn hj hr
  have hs : Separated s (L++M) := hn.imp (fun h => hj.ne h)
  have hs' : Separated r (L++M) := hn.imp (fun h => hi.ne h)
  refine ⟨h₁,h₂.trans ?_⟩
  rw [planeCost_eq _ _ _ _ hs,planeCost_eq _ _ _ _ hs']
  have hh := orderPlanes_spec (height ∘ a) L M (d := d) hs'
  have ht : orderPlanes (height ∘ a) L M d hs = orderPlanes (height ∘ a) L M d hs' :=
    (orderPlanes_spec _ _ _ hs).unique hs (hh.translate b)
  rw [ht]
  congr 1

omit [NeZero d] [NeZero (d-1)] in
lemma Version.translate (hf : Version D F G) (b : ℝ) :
    Version (Static.translate D b) (shiftedField F b) (shiftedField G b) := by
  refine ⟨fun y i z => hf.unit _ _ _,fun i => ?_,fun i z hz => hf.agrees i _ hz⟩
  exact (hf.measurable i).comp (measurable_fst.prodMk
    ((measurable_fst.comp measurable_snd).prodMk
      ((measurable_snd.comp measurable_snd).add_const _)))

namespace Anchor

variable {δ x : ℝ}

lemma Model.read_word (h : Model D F q) (B : Board d) (b : ℝ) :
    D.ν.map (fun y => (D.p b y,signs (fun y => shiftedField F b y 0) B.s y)) =
    D.ν.map (fun y => (D.p 0 y,signs (fun y => F y 0) B.s y)) := by
  obtain ⟨A,hw,hA⟩ := h.generated
  have he := h.source.read_shift A hw B.widths b
  refine Eq.trans (Measure.map_congr ?_) (he.trans (Measure.map_congr ?_))
  · filter_upwards [hA b] with y hy
    rw [hy]
    congr 1
    funext i
    simp only [Angular.RankOne.moved,one_mul,signs,shiftedField]
  filter_upwards [hA 0] with y hy
  rw [hy]

omit [NeZero (d-1)] in
private lemma word_map (B : Board d) (x : ℝ) :
    Measurable (fun z : ℝ × (Fin B.count → ℂ) =>
      (B.L.map z.2).prod - UniformColour.phase (x*z.1)) := by
  refine Measurable.sub ?_ (by unfold UniformColour.phase; fun_prop)
  induction B.L with
  | nil => exact measurable_const
  | cons i t ih =>
    simp only [List.map_cons,List.prod_cons]
    exact ((measurable_pi_apply _).comp measurable_snd).mul ih

lemma shift_close (h : Model D F q) (B : Board d) (b : ℝ)
    (hc : Close D.ν (word B F) (D.space x) δ) :
    Close D.ν (word B (shiftedField F b)) ((Static.translate D b).space x) δ := by
  let U := fun y => (D.p 0 y,signs (fun y => F y 0) B.s y)
  let V := fun y => (D.p b y,signs (fun y => shiftedField F b y 0) B.s y)
  let f := fun z : ℝ × (Fin B.count → ℂ) => (B.L.map z.2).prod - UniformColour.phase (x*z.1)
  have hu : Measurable U := (h.measurable 0).prodMk (signs_measurable (h.fixed 0) _)
  have hv : Measurable V :=
    (h.measurable b).prodMk (signs_measurable (fun _ => h.fixed 0 _) _)
  have hf : Measurable f := word_map B x
  have he : D.ν.map V = D.ν.map U := Model.read_word h B b
  have hr : word B (shiftedField F b) - (Static.translate D b).space x = f ∘ V := by
    unfold Static.translate Cut.space
    simp only [zero_add]
    rfl
  constructor <;> rw [hr]
  · rw [←memLp_map_measure_iff hf.aestronglyMeasurable hv.aemeasurable,he,
      memLp_map_measure_iff hf.aestronglyMeasurable hu.aemeasurable]
    exact hc.finite
  rw [←toReal_eLpNorm,←eLpNorm_map_measure hf.aestronglyMeasurable hv.aemeasurable,he,
    eLpNorm_map_measure hf.aestronglyMeasurable hu.aemeasurable,toReal_eLpNorm]
  exact hc.bound

omit [IsMarkovKernel κ] in
lemma Access.translate (ha : Access D F J) (h : Model D F q) (b : ℝ) :
    Access (Static.translate D b) (shiftedField F b) J := by
  intro x hx δ hd
  obtain ⟨B,hb,ht⟩ := ha x hx δ hd
  exact ⟨B,shift_close h B b hb,ht⟩

end Anchor
open Anchor

theorem Family.translated (A : Family) (hd : 2 ≤ d)
    {G : PhysicalSpace d → Fin (d-1) → ℝ × ℝ → ℂ}
    (hf : Version (A.D d) (observed d) G) (C : Cutoff) :
    Translated (A.D d) G C := by
  have h := A.model d hd
  obtain ⟨S,hS,hP,κ,hκ,J,hJ,P,hν,hp⟩ := A.realized d hd
  have ha := (access P h hν hp).continuation (J.continuation h.hermitian h.traceless)
  have hr := (J.continuation h.hermitian h.traceless).harmonic hJ hP h.traceless
  obtain ⟨B,hb⟩ := uniform_bounds C (NeZero.one_le : 1 ≤ d)
  obtain ⟨R,_,hM⟩ := (hr.derivative hd h.hermitian h.traceless h.nonzero C).vectors
    hb h.hermitian h.traceless h.nonzero
  intro b M hm
  have hf' := hf.translate b
  let : SFinite (translate (A.D d) b).ν := h.finite
  have hpm (x : ℝ) : Measurable ((translate (A.D d) b).space x) := by
    have hz : Continuous UniformColour.phase := by unfold UniformColour.phase; fun_prop
    exact hz.measurable.comp (measurable_const.mul (h.measurable (0+b)))
  have ha' := (ha.translate h b).version_of hpm hf'
  obtain ⟨H,hH,hv⟩ := hM M hm
  exact ⟨spaceFactor H,by unfold spaceFactor; positivity,
    fun _ he hu _ hx => ha'.space_of (hf'.isometry (h.isometry.translate b))
      hf'.measurable hf'.unit hpm hv hH.le he hu hx⟩

end Kpz.Headline.Static
