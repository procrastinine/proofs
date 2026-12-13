import Kpz.Profile.WaveUniformLogVariance

/-!
# Movement of a quotient line along a path

The projection estimate can be tested against the line at any
earlier vertex. The expected loss of overlap is at most the sum
of the one-step costs, divided by the dimension.
-/

noncomputable section

open Matrix Real MeasureTheory Kpz.Profile.Scatter
open scoped Matrix.Norms.L2Operator

namespace Kpz.Profile.UniformColour.Certificate.Angular.RankOne

open Square.Rotation Groups

variable {n : ℕ} [NeZero n] {ι : Type} [Fintype ι] {Ω : Type*} [MeasurableSpace Ω]
  {μ : Measure Ω} {p : Ω → ι → Line n} {U V : Ω → RotationGroup n}
  {L : List ι} {i : ι} {R : ℝ} {s : ι → RowLabel}

lemma integrable_image {Y : Type} [TopologicalSpace Y] [MeasurableSpace Y] [CompactSpace Y]
    [OpensMeasurableSpace Y] {f : Y → ℝ} (hf : Continuous f)
    {g : Ω → Y} (hg : Measurable g) [IsFiniteMeasure μ] :
    Integrable (fun x => f (g x)) μ :=
  (integrable_map_measure hf.aestronglyMeasurable hg.aemeasurable).mp
    (Coherent.integrable_cont hf)

def testAt (j : Fin n) (z : ℂ) (q : (RotationGroup n × RotationGroup n) × Line n) :=
  scalar (changeTest (slit q.1.1.val j) q.1.2.val j z) q.2.val

omit [NeZero n] in
lemma testAt_continuous (j : Fin n) (z : ℂ) : Continuous (testAt j z) := by
  have ht : Continuous (fun q : (RotationGroup n × RotationGroup n) × Line n =>
      slit q.1.1.val j) := (slit_continuous j).comp (continuous_fst.comp continuous_fst)
  have hu {k} (hk : k ≤ n) : Continuous (fun q : (RotationGroup n × RotationGroup n) × Line n =>
      screen q.1.2.val hk) := (screen_continuous hk).comp (continuous_snd.comp continuous_fst)
  have h₁ := hu j.isLt
  have h₀ := hu j.isLt.le
  unfold testAt scalar changeTest variation
  fun_prop

def lossAt (j : Fin n) (q : RotationGroup n × RotationGroup n) :=
  1 - scalar (slit q.1.val j) (slit q.2.val j)

omit [NeZero n] in
lemma lossAt_continuous (j : Fin n) : Continuous (lossAt j) :=
  continuous_const.sub (Complex.continuous_re.comp
    (((slit_continuous j).comp continuous_fst).matrix_mul
      ((slit_continuous j).comp continuous_snd)).matrix_trace)

variable (hs : ∀ i, Small R (s i)) (w : ℂ) (j : Fin n)

def framePair (B L : List ι) (q : Trial n ι) :=
  ((side n hs B w).basis q,(side n hs L w).basis q)

lemma framePair_measurable (B L : List ι) : Measurable (framePair hs w (n:=n) B L) :=
  (side n hs B w).basis_measurable.prodMk (side n hs L w).basis_measurable

omit [Fintype ι] in
lemma framePair_local (B A : List ι) : Supported (A++B) (framePair hs w (n:=n) B (A++B)) := by
  intro a b W he
  exact Prod.ext ((side n hs B w).basis_local a b W
    (fun k hk => he k (List.mem_append_right _ hk)))
    ((side n hs (A++B) w).basis_local a b W he)

def lineLoss (B L : List ι) (q : Trial n ι) := lossAt j (framePair hs w B L q)

def moveSum (L : List ι) := (L.map fun i => moveSize (params hs w i)).sum

variable [IsProbabilityMeasure μ]

lemma Draw.loss_integrable (h : Draw μ p U V) (B L : List ι) :
    Integrable (fun x => lineLoss hs w j B L (p x,U x)) μ := by
  have he := integrable_image (μ := μ) (lossAt_continuous j)
    ((framePair_measurable hs w B L).comp h.seed)
  exact he

omit [Fintype ι] in
lemma lineLoss_self (B : List ι) (q : Trial n ι) : lineLoss hs w j B B q = 0 := by
  let U := (side n hs B w).basis q
  change 1 - scalar (slit U.val j) (slit U.val j) = 0
  rw [scalar,(slit_star (unit U) j).isIdempotentElem.eq,slit_trace (unit U) j,
    Complex.one_re,sub_self]

omit [Fintype ι] in
lemma lineLoss_next (B L : List ι) (q : Trial n ι) (i : ι) (hp : IsLine (q.1 i)) :
    lineLoss hs w j B (i::L) q ≤ lineLoss hs w j B L q -
      testAt j (params hs w i) (framePair hs w B L q,q.1 i) := by
  let U := (side n hs L w).basis q
  let W := (side n hs (i::L) w).basis q
  let T := (side n hs B w).basis q
  let z := params hs w i
  have ht : (W.valᴴ * patch (q.1 i).val z * U.val).BlockTriangular id := by
    change (((side n hs (i::L) w).basis q).valᴴ * patch (q.1 i).val (params hs w i) *
      ((side n hs L w).basis q).val).BlockTriangular id
    rw [basis_upper]
    exact QR.transport_upper (det_mul_ne (patch_det _ _) ((side n hs L w).product_det q))
  change 1-scalar (slit T.val j) (slit W.val j) ≤
    1-scalar (slit T.val j) (slit U.val j)-scalar (changeTest (slit T.val j) U.val j z) (q.1 i).val
  obtain ⟨v,hv,he⟩ := hp
  rw [he] at ht ⊢
  have hh := changeTest_le (z := z) (slit_star (unit T) j) (unit U) (unit W) j hv ht
  linarith only [hh]

set_option maxHeartbeats 400000 in
lemma Draw.lineLoss_step (h : Draw μ p U V) (hn : 1 < n) (B A : List ι) (hi : i ∉ A++B) :
    (∫ x, lineLoss hs w j B (i::A++B) (p x,U x) ∂μ) ≤
      (∫ x, lineLoss hs w j B (A++B) (p x,U x) ∂μ) + moveSize (params hs w i)/n := by
  let F := framePair hs w (n:=n) B (A++B)
  let z := params hs w i
  let G := fun q P => testAt j z (F q,P)
  have : OpensMeasurableSpace ((RotationGroup n × RotationGroup n) × Line n) :=
    Prod.opensMeasurableSpace
  have hF : Measurable F := framePair_measurable hs w B (A++B)
  have hm : Measurable (Function.uncurry G) := by
    have he := (testAt_continuous j z).measurable.comp
      ((hF.comp (measurable_fst (β:=Line n))).prodMk measurable_snd)
    exact he
  have hh : Integrable (fun x => G (p x,U x) (p x i)) μ := by
    have he := integrable_image (μ := μ) (testAt_continuous j z)
      ((hF.comp h.seed).prodMk (h.line i).measurable)
    exact he
  have hl : ∀ P, Supported (A++B) (fun q => G q P) :=
    fun P a b W he => congrArg (fun X => testAt j z (X,P)) (framePair_local hs w B A a b W he)
  have hg := h.average hi G hl hm hh
  have hu : -(moveSize z/n) ≤ ∫ x, G (p x,U x) (p x i) ∂μ := by
    rw [hg]
    let J (q : RotationGroup n × RotationGroup n) := (trace (changeTest (slit q.1.val j) q.2.val j z)).re / n
    have hj : Continuous J := by
      have ht := (slit_continuous j).comp (continuous_fst (Y:=RotationGroup n))
      have h₁ := (screen_continuous j.isLt).comp (continuous_snd (X:=RotationGroup n))
      have h₀ := (screen_continuous j.isLt.le).comp (continuous_snd (X:=RotationGroup n))
      unfold J changeTest variation
      fun_prop
    have hint := integrable_image (μ := μ) hj (hF.comp h.seed)
    have hmean q : (∫ P, G q P ∂lineLaw n) = J (F q) :=
      line_scalar hn (changeTest (slit (F q).1.val j) (F q).2.val j z)
    simp_rw [hmean]
    refine (show -(moveSize z/n) = ∫ _ : Ω, -(moveSize z/n) ∂μ by simp).trans_le
      (integral_mono (integrable_const _) hint (fun x => ?_))
    rw [← neg_div]
    let fs := F (p x,U x)
    exact div_le_div_of_nonneg_right (changeTest_trace (slit_star (unit fs.1) j)
      (slit_trace (unit fs.1) j) (unit fs.2) j z) (by positivity)
  have hj := h.loss_integrable hs w j B (A++B)
  refine (integral_mono_ae (h.loss_integrable hs w j B (i::A++B)) (hj.sub hh)
    ((h.line i).quasiMeasurePreserving.ae lineLaw_line |>.mono fun x hx =>
      lineLoss_next hs w j B (A++B) (p x,U x) i hx)).trans ?_
  simp only [Pi.sub_apply]
  rw [integral_sub hj hh,sub_eq_add_neg]
  exact add_le_add le_rfl (neg_le.mp hu)

theorem Draw.lineLoss_bound (h : Draw μ p U V) (hn : 1 < n) (B A : List ι)
    (hd : (A++B).Nodup) :
    (∫ x, lineLoss hs w j B (A++B) (p x,U x) ∂μ) ≤ moveSum hs w A/n := by
  induction A with
  | nil => simp [lineLoss_self,moveSum]
  | cons i A ih =>
    obtain ⟨hi,hA⟩ := List.nodup_cons.mp hd
    refine (h.lineLoss_step hs w j hn B A hi).trans ((add_le_add (ih hA) le_rfl).trans ?_)
    simp only [moveSum,List.map_cons,List.sum_cons,add_div,add_comm,le_refl]

end Kpz.Profile.UniformColour.Certificate.Angular.RankOne
