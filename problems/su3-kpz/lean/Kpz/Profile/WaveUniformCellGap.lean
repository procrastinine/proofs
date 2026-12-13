import Kpz.Profile.WaveUniformHeldReadout
import Kpz.Profile.WaveUniformFrozenSum
import Kpz.Profile.WaveUniformAngularTransport

/-!
# The two edges leaving a common vertex

The incoming lines on one edge and the outgoing lines on the
other have a joint reading by the rectangle isometry. The
remaining errors are controlled separately along the two paths.
-/

noncomputable section

open Matrix Real MeasureTheory Kpz.Profile.Scatter
open scoped Matrix.Norms.L2Operator

namespace Kpz.Profile.UniformColour.Certificate.Angular.RankOne

open Square.Rotation Groups

variable {n : ℕ} [NeZero n] {ι : Type} [Fintype ι] {Ω : Type*} [MeasurableSpace Ω]
  {μ : Measure Ω} {p : Ω → ι → Line n} {U V : Ω → RotationGroup n}
  {L : List ι} {i : ι} {R : ℝ} {s : ι → RowLabel}

variable {B M : List ι}

lemma Rectangle.fixed_before (D : Rectangle n s L M) (hd : B.Disjoint (L++M))
    (q : ι → Line n) (i : ι) (hi : i ∈ B) : D.map q i = q i :=
  D.order.fixed q i (hd hi)

lemma three_square {a b c : Ω → ℝ} (ha : MemLp a 2 μ) (hb : MemLp b 2 μ) (hc : MemLp c 2 μ)
    {f : Ω → ℝ} (hf : f =ᵐ[μ] fun x => a x - b x + c x) :
    MemLp f 2 μ ∧ (∫ x, f x^2 ∂μ) ≤
      3*((∫ x, a x^2 ∂μ)+(∫ x, b x^2 ∂μ)+(∫ x, c x^2 ∂μ)) := by
  have hm : MemLp f 2 μ := ((ha.sub hb).add hc).ae_eq hf.symm
  have hi : Integrable (fun x => a x^2+b x^2) μ := ha.integrable_sq.add hb.integrable_sq
  have hj : Integrable (fun x => 3*(a x^2+b x^2+c x^2)) μ :=
    (hi.add hc.integrable_sq).const_mul 3
  refine ⟨hm,(integral_mono_ae hm.integrable_sq hj ?_).trans_eq ?_⟩
  · filter_upwards [hf] with x hx
    rw [hx]
    nlinarith only [sq_nonneg (a x+b x),sq_nonneg (b x+c x),sq_nonneg (a x-c x)]
  rw [integral_const_mul,integral_add hi hc.integrable_sq,integral_add ha.integrable_sq hb.integrable_sq]

variable (hs : ∀ i, Small R (s i)) (w : ℂ) (j : Fin n) (c : ℝ)

def edgeGap (D : Rectangle n s L M) (B : List ι) (q : Trial n ι) :=
  logCut hs w j (L++B) (D.map q.1,q.2) - logCut hs w j (M++B) q

def pairedTest (D : Rectangle n s L M) (B : List ι) (q : Trial n ι) :=
  scalar (held hs w j B q) (difference s L M D.map q.1)

lemma Rectangle.edgeGap_eq (D : Rectangle n s L M) (hd : B.Disjoint (L++M))
    (q : Trial n ι) (he : difference s L M D.map q.1 =
      current s L (D.map q.1) - current s M q.1) :
    edgeGap hs w j D B q = remainder hs w j c B L (D.map q.1,q.2)
      - remainder hs w j c B M q + c * pairedTest hs w j D B q := by
  have h₁ := logCut_local hs w j B _ _ q.2 (D.fixed_before hd q.1)
  have h₂ := held_local hs w j B _ _ q.2 (D.fixed_before hd q.1)
  rcases q with ⟨q,W⟩
  dsimp only [edgeGap,remainder,pairedTest] at h₁ h₂ ⊢
  rw [h₁,h₂,he,scalar_sub]
  ring

variable [IsProbabilityMeasure μ]

theorem Draw.cell_gap (h : Draw μ p U V) (hn : 1 < n) (D : Rectangle n s L M)
    (hs' : Separated s (L++M)) (hd : B.Disjoint (L++M)) (hb : B.Nodup)
    (hr : 0 < R) {H : ℝ} (hL : moveSum hs w L / n ≤ H) (hM : moveSum hs w M / n ≤ H) :
    let f := fun x => edgeGap hs w j D B (p x,U x)
    MemLp f 2 μ ∧ (∫ x, f x^2 ∂μ) ≤
      3*(pathCost hs w c n H L + pathCost hs w c n H M + c^2 * (((n:ℝ)-1)/n^2 *
        (duration n s L + duration n s M - 2*D.covariance))) := by
  have hh := List.nodup_append.mp D.distinct
  have hl : (L++B).Nodup := List.nodup_append.mpr
    ⟨hh.1,hb,fun i hi k hk e => hd hk (by rw [← e]; exact List.mem_append_left _ hi)⟩
  have hm : (M++B).Nodup := List.nodup_append.mpr
    ⟨hh.2.1,hb,fun i hi k hk e => hd hk (by rw [← e]; exact List.mem_append_right _ hi)⟩
  obtain ⟨ha,ha'⟩ := (D.intermediate h).remainder_variance hs w j c hn B L hl hL
  obtain ⟨he,he'⟩ := h.remainder_variance hs w j c hn B M hm hM
  let f := fun x => pairedTest hs w j D B (p x,U x)
  have hi : MemLp f 2 μ ∧ (∫ x, f x ^ 2 ∂μ) = ((n:ℝ)-1)/n^2 *
      (duration n s L + duration n s M - 2*D.covariance) := by
    have he := h.held_probe (side n hs B w) D hn hs' hd j
    exact he
  have hv := h.array.quasiMeasurePreserving.ae (D.two_paths hs hr)
  obtain ⟨hf,hf'⟩ := three_square ha he (hi.1.const_mul c)
    (f:=fun x => edgeGap hs w j D B (p x,U x))
    (hv.mono fun x hx => D.edgeGap_eq hs w j c hd (p x,U x) hx.1)
  refine ⟨hf,hf'.trans (mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add ha' he') ?_) (by norm_num))⟩
  simp_rw [mul_pow]
  rw [integral_const_mul,hi.2]

end Kpz.Profile.UniformColour.Certificate.Angular.RankOne
