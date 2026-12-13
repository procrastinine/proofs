import Kpz.Profile.WaveUniformGridScale
import Kpz.Profile.WaveUniformGridWords
import Kpz.Profile.WaveUniformCellPhase

/-!
# The long diagonal and the two last edges

For a fixed number of divisions it is enough to take a sufficiently
fine approximation to each displacement. The variance bounds then
hold uniformly on the circle, even though the phase readings only
approximate each displacement.
-/

noncomputable section

open Matrix Real MeasureTheory Kpz.Profile.Scatter
open scoped Matrix.Norms.L2Operator

namespace Kpz.Profile.UniformColour.Certificate.Angular.RankOne

open Square.Rotation Groups

variable {n m : ℕ} [NeZero n] {Ω : Type*} [MeasurableSpace Ω] {D : Cut Ω}
  {F : Ω → ℝ × ℝ → ℂ} {Q : SquareMatrix n} {s : Fin m → RowLabel} {L M : List (Fin m)}
  {δ ε a b h t u R q l : ℝ}

open Kpz.Profile.UniformColour.Certificate.Segment Filter Set
open scoped Topology

variable {x : ℝ}

structure Resolution {d : ℝ} (S : Sampling d x) (δ : ℝ) : Prop where
  positive : 0 < δ
  mesh : δ ≤ fineStep d
  motion : 64*δ^2*sharedRadius d^2*d*(d+1) ≤ 1
  energy : δ^2*d*(d+1) ≤ S.s
  error : (δ+δ)^2 ≤ S.s*S.w*(log (2*d)/575)^2

theorem Resolution.eventually {d : ℝ} (S : Sampling d x) (hd : Large d) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), Resolution S δ := by
  have hl := zero_lt_one.trans_le (shared_log hd)
  have hs := S.time hd
  have hw := (S.bounds hd).1
  have ht : Tendsto (fun δ : ℝ => δ) (𝓝[>] (0:ℝ)) (𝓝 (0:ℝ)) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have h₁ := ((((ht.pow 2).const_mul 64).mul_const (sharedRadius d^2)).mul_const d).mul_const (d+1)
  have h₂ := ((ht.pow 2).mul_const d).mul_const (d+1)
  have h₃ := (ht.add ht).pow 2
  filter_upwards [self_mem_nhdsWithin,ht.eventually (gt_mem_nhds hd.fine.1),
    h₁.eventually (gt_mem_nhds (show 64*(0:ℝ)^2*sharedRadius d^2*d*(d+1) < 1 by simp)),
    h₂.eventually (gt_mem_nhds (show (0:ℝ)^2*d*(d+1)<S.s by simpa using hs)),
    h₃.eventually (gt_mem_nhds (show (0+0:ℝ)^2<S.s*S.w*(log (2*d)/575)^2 by simp only [add_zero,zero_pow (by decide : 2 ≠ 0)]; positivity))] with δ ha hb hc he hf
  exact ⟨ha,hb.le,hc.le,he.le,hf.le⟩

abbrev BoardAt (D : Cut Ω) (F : Ω → ℝ × ℝ → ℂ) (n : ℕ) {x : ℝ}
    (S : Sampling n x) (δ : ℝ) :=
  Panel D F n S.k (fineStep n) (middleStep n) S.s (finishTime n x) δ

namespace Panel

variable {S : Sampling n x} (P : BoardAt D F n S δ)

omit [NeZero n] in
theorem small (hd : Large n) (hδ : Resolution S δ) :
    ∀ i, Small (sharedRadius n) (P.s i) := by
  obtain ⟨hr,hv,hh⟩ := shared_geometry hd
  have h₁ := hδ.mesh.trans hv
  intro i
  rw [Small,abs_mul,abs_of_pos hr]
  constructor
  · linarith only [hh,mul_le_mul_of_nonneg_right (P.speed i) hr.le,
      mul_le_mul_of_nonneg_right h₁ hr.le]
  linarith only [hh,mul_le_mul_of_nonneg_right ((P.width i).trans h₁) hr.le]

end Panel

variable {S : Sampling n x} (P : BoardAt D F n S δ)
variable {Ξ : Type*} [MeasurableSpace Ξ] {μ : Measure Ξ} [IsProbabilityMeasure μ]
  {p : Ξ → Fin P.count → Line n} {U V : Ξ → RotationGroup n}

lemma below {d : ℝ} (S : Sampling d x) : S.r ≤ S.k := by
  unfold Kpz.Profile.UniformColour.Certificate.Segment.Sampling.k
  omega

theorem Classical.diagonal (hC : Classical D.ν F Q) (hn : 1 < n) (hf : Regular D.ν F)
    (hq : Q.IsHermitian) (hz : trace Q = 0) (hm : trace (Q*Q) = n)
    (hp : ∀ t, Measurable (D.p t)) (hscale : ScaleLaw D) (hc : Clock.UnitCost D)
    (hfin : D.Finite) (hl : Law D n) (hcell : Segment.CellControl D n) (hd : Large n) (hx : x ∈ Icc (0:ℝ) 5)
    (hδ : Resolution S δ)
    (hs : ∀ i, Small (sharedRadius n) (P.s i)) {w : ℂ} (hw : ‖w‖ = 1)
    (j : Fin n) (hμ : Draw μ p U V) :
    ‖hμ.point hs P.injective w j (steps P.A S.r) -
      hμ.point hs P.injective w j (steps P.B S.r)‖ ≤ sharedRadius n*sharedCost n := by
  obtain ⟨hr,hv,hh⟩ := shared_geometry hd
  obtain ⟨hw₀,hb,h₁,h₂⟩ := S.bounds hd
  apply le_of_sq_le_sq _ (mul_nonneg hr.le (sharedCost_nonneg hd))
  have hw₁ : ∀ i, (P.s i).r ≤ 1 :=
    fun i => ((P.width i).trans hδ.mesh).trans hd.fine.2.2.2.2
  exact (hC.grid hn hf hq hz hm P.injective hw₁ hs hr hw j hμ P.A P.B
      P.distinct.of_append_right P.along P.across hd.fine.1 (S.time hd) hw₀.le (scaled_log hd)
      (le_trans (by gcongr) hh) (S.interval hd).1 hδ.mesh hδ.motion hδ.energy hδ.error
      (hl.cell_phase hd hcell hp hscale hc hfin hw₀ h₁ h₂ hd.fine.1 (S.time hd) (S.cube hd))
      (S.interval hd).2 hb (padding_bounds hd).1 (padding_bounds hd).2 le_rfl).trans
    (S.long_cost hd hx)

end Kpz.Profile.UniformColour.Certificate.Angular.RankOne
