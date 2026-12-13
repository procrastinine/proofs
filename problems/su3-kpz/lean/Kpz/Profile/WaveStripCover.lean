module

public import Kpz.Profile.WaveStripChart

/-!
# A countable family of disks in the rapidity strip

Whenever two of the disks intersect, their intersection contains the
real part of each of its points. This supplies an interval of real
arguments for the identity theorem. Testing there on rational points
suffices, which permits all the exceptional sets to be discarded at
once.
-/
@[expose] public section
noncomputable section
open Complex Filter MeasureTheory Set Metric
open scoped Topology InnerProductSpace ComplexConjugate ENNReal

namespace Kpz.Profile.Cut

theorem rational_identity {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f g : ℂ → E} {U : Set ℂ} (hf : AnalyticOnNhd ℂ f U) (hg : AnalyticOnNhd ℂ g U)
    (ho : IsOpen U) (hc : IsPreconnected U) {t : ℝ} (ht : (t : ℂ) ∈ U)
    (he : ∀ r : ℚ, ((r : ℝ) : ℂ) ∈ U → f (r : ℝ) = g (r : ℝ)) :
    EqOn f g U := by
  refine hf.eqOn_of_preconnected_of_frequently_eq hg hc ht ?_
  rw [frequently_nhdsWithin_iff, frequently_iff]
  intro S hS
  obtain ⟨δ,hδ,hb⟩ := Metric.mem_nhds_iff.mp (inter_mem hS (ho.mem_nhds ht))
  obtain ⟨r,hr,hr'⟩ := exists_rat_btwn (lt_add_of_pos_right t hδ)
  have h : ((r:ℝ):ℂ) ∈ ball (t : ℂ) δ := by
    rw [mem_ball_iff_norm,← ofReal_sub,norm_real,Real.norm_eq_abs,
      abs_of_pos (sub_pos.mpr hr)]
    linarith
  exact ⟨_, (hb h).1, he r (hb h).2,fun hx => hr.ne' (ofReal_injective hx)⟩

namespace StripKernel

abbrev Disk := ℚ × {r : ℚ // 0 < (r:ℝ) ∧ (r:ℝ) < 1/2}

instance : Nonempty Disk := ⟨(0,⟨1/4,by norm_num⟩)⟩

def disk (i : Disk) : Set ℂ := ball ((i.1:ℝ):ℂ) (i.2.val:ℝ)

theorem disk_subset (i : Disk) : disk i ⊆ strip :=
  ball_subset_closedBall.trans (closedBall_subset_strip _ i.2.property.2)

theorem disk_real {i : Disk} {z : ℂ} (hz : z ∈ disk i) : (z.re:ℂ) ∈ disk i := by
  apply mem_ball_iff_norm.mpr
  rw [← ofReal_sub,norm_real,Real.norm_eq_abs]
  have h := (abs_re_le_norm (z-((i.1:ℝ):ℂ))).trans_lt (mem_ball_iff_norm.mp hz)
  simpa only [sub_re,ofReal_re] using h

theorem disk_cover {z : ℂ} (hz : z ∈ strip) : ∃ i, z ∈ disk i := by
  obtain ⟨r,hr,hr'⟩ := exists_rat_btwn (show |z.im| < 1/2 from hz)
  obtain ⟨q,hq⟩ := exists_rat_near z.re (sub_pos.mpr hr)
  refine ⟨(q,⟨r,(abs_nonneg _).trans_lt hr,hr'⟩), mem_ball_iff_norm.mpr ?_⟩
  refine (norm_le_abs_re_add_abs_im _).trans_lt ?_
  simp only [sub_re,ofReal_re,sub_im,ofReal_im,sub_zero]
  linarith

theorem disk_choice :
    ∃ (e : ℕ → Disk) (index : ℂ → ℕ), Measurable index ∧
      ∀ z ∈ strip, z ∈ disk (e (index z)) := by
  classical
  obtain ⟨e,he⟩ := exists_surjective_nat Disk
  have h (z : ℂ) : ∃ n, z ∉ strip ∨ z ∈ disk (e n) := by
    by_cases hz : z ∈ strip
    · obtain ⟨i,hi⟩ := disk_cover hz
      obtain ⟨n,rfl⟩ := he i
      exact ⟨n,Or.inr hi⟩
    exact ⟨0,Or.inl hz⟩
  refine ⟨e,fun z => Nat.find (h z), measurable_find h ?_,
    fun z hz => (Nat.find_spec (h z)).resolve_left (not_not.mpr hz)⟩
  exact fun n => strip_open.measurableSet.compl.union isOpen_ball.measurableSet

theorem glue {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {e : ℕ → Disk} {index : ℂ → ℕ}
    (hc : ∀ z ∈ strip, z ∈ disk (e (index z)))
    {f : ℕ → ℂ → E} (ha : ∀ n, AnalyticOnNhd ℂ (f n) (disk (e n)))
    (hg : ∀ i j (r : ℚ), ((r : ℝ) : ℂ) ∈ disk (e i) → ((r : ℝ) : ℂ) ∈ disk (e j) →
      f i (r : ℝ) = f j (r : ℝ)) :
    AnalyticOnNhd ℂ (fun z => f (index z) z) strip := by
  intro z hz
  let i := index z
  have hi := hc z hz
  refine (ha i z hi).congr ?_
  filter_upwards [isOpen_ball.mem_nhds hi] with w hw
  let j := index w
  have hj := hc w (disk_subset _ hw)
  exact rational_identity ((ha i).mono inter_subset_left) ((ha j).mono inter_subset_right)
    (isOpen_ball.inter isOpen_ball)
    ((convex_ball _ _).inter (convex_ball _ _)).isPreconnected
    ⟨disk_real hw,disk_real hj⟩ (fun r h => hg i j r h.1 h.2) ⟨hw,hj⟩

theorem extend {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {g : ℝ → H} (A : StripKernel (fun u t => ⟪g u,g t⟫_ℂ))
    (L : H →L[ℂ] Lp ℂ 2 μ) :
    Nonempty (AnalyticVersion (fun t => L (g t)) strip) := by
  classical
  obtain ⟨e,index,hm,hc⟩ := disk_choice
  let V (n : ℕ) : AnalyticVersion (fun t => L (g t)) (disk (e n)) :=
    Classical.choice (A.chart L _ (e n).2.property.1 (e n).2.property.2)
  refine ⟨⟨fun z => (V (index z)).value z,fun p => (V (index p.1)).path p,
    glue hc (fun n => (V n).analytic) (fun i j r hi hj =>
      ((V i).real _ hi).trans ((V j).real _ hj).symm),
    fun t _ => (V _).real _ (hc _ (strip_real t)),?_,
    fun z hz => (V _).version z (hc z hz),?_⟩⟩
  · have hp : Measurable (fun p : (ℂ × X) × ℕ => (V p.2).path p.1) :=
      measurable_from_prod_countable_left fun n => (V n).measurable
    exact hp.comp (measurable_id.prodMk (hm.comp measurable_fst))
  · have he (n : ℕ) (r : ℚ) : ∀ᵐ x ∂μ, ((r:ℝ):ℂ) ∈ disk (e n) →
        (V n).path ((r:ℝ),x) = L (g (r:ℝ)) x := by
      by_cases h : ((r:ℝ):ℂ) ∈ disk (e n)
      · filter_upwards [(V n).version _ h] with x hx _
        rw [← (V n).real _ h]
        exact hx.symm
      exact ae_of_all _ fun _ h' => (h h').elim
    filter_upwards [ae_all_iff.mpr fun i => (V i).analytic_path,
      ae_all_iff.mpr fun i => ae_all_iff.mpr (he i)] with x hx hx'
    exact glue hc hx (fun i j r hi hj => (hx' i r hi).trans (hx' j r hj).symm)

end StripKernel
end Kpz.Profile.Cut
