import Kpz.Profile.WaveUniformRepresentative
import Kpz.Profile.WaveUniformRectangle
import Kpz.Profile.WaveUniformDisjoint
import Kpz.Profile.WaveSquareJoint

/-!
# A list of independent rank-one transports

The sampling law consists of a product of Haar lines and two
independent Haar bases. At each step the weighted quotient
volume and the two image planes are functions of all the earlier
lines and of the initial basis. They are therefore independent of
the next line.
-/

noncomputable section

open Matrix MeasureTheory ProbabilityTheory Kpz.Profile.Scatter
open scoped Matrix.Norms.L2Operator ComplexConjugate

namespace Kpz.Profile.UniformColour.Certificate.Angular.RankOne

open Square.Rotation Groups

variable {n k : ℕ} [NeZero n] {ι : Type} [Fintype ι] {Ω : Type*} [MeasurableSpace Ω]
  {μ : Measure Ω} {p : Ω → ι → Plane (Fin n)} {U V : Ω → RotationGroup n}

abbrev Trial (n : ℕ) (ι : Type) := (ι → Plane (Fin n)) × RotationGroup n

abbrev Draw (μ : Measure Ω) (p : Ω → ι → Plane (Fin n)) (U V : Ω → RotationGroup n) :=
  MeasurePreserving (fun x => (p x, U x, V x)) μ
    ((ArrayLaw n ι).prod ((haar n).prod (haar n)))

namespace Draw

variable (h : Draw μ p U V)
include h

lemma array : MeasurePreserving p μ (ArrayLaw n ι) := measurePreserving_fst.comp h

lemma line (i : ι) : MeasurePreserving (fun x => p x i) μ (lineLaw n) :=
  (measurePreserving_eval (fun _ : ι => lineLaw n) i).comp h.array

lemma seed : Measurable (fun x => (p x,U x)) := h.measurable.fst.prodMk h.measurable.snd.fst

lemma read (i : ι) : ∀ᵐ x ∂μ, (∑ j, ‖representative (p x i) j‖^2) = 1 ∧
    (p x i).val = rayOf (representative (p x i)) * (rayOf (representative (p x i)))ᴴ :=
  (h.line i).quasiMeasurePreserving.ae representative_projection

lemma independent [IsProbabilityMeasure μ] {L : List ι} {i : ι}
    (F : Trial n ι → State n k) (hF : Supported L F) (hf : Measurable F) (hi : i ∉ L) :
    IndepFun (fun x => F (p x,U x)) (fun x => representative (p x i)) μ := by
  have : Nonempty (Plane (Fin n)) := ⟨basePlane n⟩
  let f (q : Trial n ι) := representative (q.1 i)
  have hs : Supported [i] f := fun _ _ _ hp => congrArg representative (hp i (by simp))
  have hm : Measurable f := representative_measurable.comp ((measurable_pi_apply i).comp measurable_fst)
  exact hF.independent hs hf hm (by simpa using hi) h

end Draw

variable (z : ι → ℂ)

omit [NeZero n] [Fintype ι] in
def elapsed (n : ℕ) (L : List ι) : ℝ := (L.map fun i => clock n (z i).re).sum

def walk (L : List ι) (q : ι → Plane (Fin n)) : SquareMatrix n :=
  (L.map fun i => site (rayOf (representative (q i))) (z i)).prod

omit [Fintype ι] in
lemma walk_cons (L : List ι) (q : ι → Plane (Fin n)) (i : ι) :
    walk z (i::L) q = site (rayOf (representative (q i))) (z i) * walk z L q := rfl

omit [Fintype ι] in
lemma walk_entries (L : List ι) :
    Coefficients (fun q : Trial n ι => walk z L q.1) := by
  induction L with
  | nil => exact Coefficients.const _
  | cons i L ih =>
    refine Coefficients.mul ?_ ih
    apply Measurable.of_eval
    intro a
    apply Measurable.of_eval
    intro b
    have hm : Measurable (fun q : Trial n ι => representative (q.1 i)) :=
      representative_measurable.comp ((measurable_pi_apply i).comp measurable_fst)
    change Measurable (fun q : Trial n ι =>
      site (rayOf (representative (q.1 i))) (z i) a b)
    simp only [site,Matrix.smul_apply,smul_eq_mul,Matrix.add_apply,Matrix.mul_apply,
      Fin.sum_univ_one,conjTranspose_apply,rayOf,replicateCol_apply]
    exact measurable_const.mul (measurable_const.add
      (measurable_const.mul ((hm.eval (a:=a)).mul (continuous_star.measurable.comp (hm.eval (a:=b))))))

omit [Fintype ι] in
lemma walk_agree (L : List ι) {p q : ι → Plane (Fin n)} (h : ∀ i ∈ L, p i = q i) :
    walk z L p = walk z L q := by
  rw [walk,walk]
  apply congrArg List.prod
  apply List.map_congr_left
  intro i hi
  simp only [h i hi]

lemma Draw.walk_det (h : Draw μ p U V) (L : List ι) :
    ∀ᵐ x ∂μ, (walk z L (p x)).det ≠ 0 := by
  induction L with
  | nil => exact ae_of_all _ fun _ => by simp [walk]
  | cons i L ih =>
    filter_upwards [ih,h.read i] with x hx he
    rw [walk_cons,Matrix.det_mul,site_det (NeZero.pos _) (rayOf_unit he.1),one_mul]
    exact hx

omit [NeZero n] [Fintype ι] in
lemma Track.pull_next {X : Type*} [MeasurableSpace X] {q : Ω → X} [IsProbabilityMeasure μ]
    {G : X → SquareMatrix n} {B W : X → PairFrame n k}
    {a t : ℝ} {v : Ω → Fin n → ℂ} {b : ℂ}
    (prev : Track μ (fun x => B (q x)) a (fun x => G (q x)) t)
    (h : FrameLaw μ v) (hq : Measurable q)
    (ha : Measurable (weighted B a G t)) (hw : Coefficients W)
    (hc : ∀ᵐ x ∂μ, Carries (G (q x)) (B (q x)) (W (q x)))
    (hx : Measurable v) (hu : ∀ᵐ x ∂μ, ∑ i, ‖v x i‖^2 = 1)
    (hi : IndepFun (fun x => input (weighted B a G t) W (q x)) v μ)
    (hs : Fine n k b.re) :
    Track μ (fun x => B (q x)) a
      (fun x => site (rayOf (v x)) b * G (q x)) (t + clock n b.re) := by
  have he : weighted (fun x => B (q x)) a (fun x => G (q x)) t = weighted B a G t ∘ q := rfl
  refine prev.next_fresh (W := fun x => W (q x)) h ?_
    (fun i j => (hw.entry i j).comp hq) hc hx hu ?_ hs
  · rw [he]
    exact ha.comp hq
  · rw [he]
    exact hi

theorem Draw.track [IsProbabilityMeasure μ] (h : Draw μ p U V)
    (a : ℝ) {M : List ι} (W : Trial n ι → PairFrame n k)
    (hw : Coefficients W) (hs : Supported M W)
    (hu : ∀ᵐ x ∂μ, (W (p x,U x))ᴴ * W (p x,U x) = 1)
    (hf : ∀ i, Fine n k (z i).re) (L : List ι) (hl : (L++M).Nodup) :
    Track μ (fun x => W (p x,U x)) a (fun x => walk z L (p x)) (elapsed z n L) := by
  induction L with
  | nil => exact Track.start hu
  | cons i L ih =>
    obtain ⟨hi,hl⟩ := List.nodup_cons.mp hl
    let G := fun q : Trial n ι => walk z L q.1
    let J := fun q => QR.orth (G q * W q)
    let A := weighted W a G (elapsed z n L)
    let F := input A J
    have hg : Coefficients G := walk_entries z L
    have hj : Coefficients J := QR.coefficients (hg.mul hw)
    have ha : Measurable A := weight_measurable hg hw _ _
    have hi' : Supported (L++M) F := by
      intro s t B he
      have h₁ := walk_agree z L (p := s) (q := t) fun i hi => he i (List.mem_append_left _ hi)
      have h₂ := hs s t B (fun i hi => he i (List.mem_append_right _ hi))
      simp only [F,input,A,J,G,weighted,h₁,h₂]
    have hc : ∀ᵐ x ∂μ, Carries (G (p x,U x)) (W (p x,U x)) (J (p x,U x)) := by
      filter_upwards [hu,h.walk_det z L] with x hx hd
      exact QR.carries hd hx
    rw [show elapsed z n (i::L) = elapsed z n L + clock n (z i).re from add_comm _ _]
    have he := Track.pull_next (G := G) (B := W) (W := J) (b := z i)
      (q := fun x => (p x,U x)) (v := fun x => representative (p x i)) (ih hl)
      (representative_law (h.line i)) h.seed ha hj hc
      (representative_measurable.comp (h.line i).measurable)
      ((h.read i).mono fun _ he => he.1)
      (h.independent F hi' (input_measurable ha hj.entry) hi) (hf i)
    simp only [walk_cons]
    exact he

end Kpz.Profile.UniformColour.Certificate.Angular.RankOne
