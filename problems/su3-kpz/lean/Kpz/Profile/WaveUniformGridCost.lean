import Kpz.Profile.WaveUniformGridDisk
import Kpz.Profile.WaveUniformGridCircle

/-!
# From the matrix on a disk to finite phase readings

The derivative at the centre of this disk is the relative
displacement of the two readings. The estimate on the circle
therefore applies to the same displacements as the original
spectral law, with an error proportional to the chosen mesh.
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


lemma Rectangle.analytic_zero (T : Rectangle n s L M) (hs : ∀ i, Small R (s i)) :
    MatrixInput (auxiliaryLaw n (Fin m)) R T.slope
      (fun y z => relative hs L M T.map y.1 (-z)) := by
  have ho : translate s 0 = s := by funext i; simp [translate]
  have hh : ∀ i, Small R (translate s 0 i) := by rw [ho]; exact hs
  have he {s' : Fin m → RowLabel} (h : s' = s) (ha : ∀ i, Small R (s' i))
      (p : Fin m → Line n) (z : ℂ) :
      relative ha L M T.map p z = relative hs L M T.map p z := by subst s'; rfl
  have ha := T.analytic 0 hh
  have hv : T.angular 0 hh = fun y z => relative hs L M T.map y.1 (-z) := by
    funext y z
    exact he ho hh _ _
  rwa [hv] at ha

variable {S : Sampling n x} (P : BoardAt D F n S δ) {A : ℝ}

omit [NeZero n] in
private lemma boundary_value {X : Type*} [MeasurableSpace X] {ν : Measure X}
    {B : X → SquareMatrix n} {W : X → ℂ → SquareMatrix n}
    (ht : MatrixInput ν R B W) (θ : ℝ) (i j : Fin n) :
    Measurable (fun y : X => W y (Arc.arc θ) i j) :=
  (ht.boundary i j).comp (show Measurable (fun y : X => (y,θ)) from
    measurable_id.prodMk measurable_const)

lemma Classical.disk_reading (hC : Classical D.ν F Q) (hn : 1 < n) (hf : Regular D.ν F)
    (hq : Q.IsHermitian) (hz : trace Q = 0) (hm : trace (Q*Q) = n)
    (T : Rectangle n s L M) (hi : Function.Injective (fun i => (s i).v))
    (hw : ∀ i, (s i).r ≤ 1) (hs : ∀ i, Small R (s i)) (hr : 0 < R)
    {B C : ℝ} (hc : 0 ≤ C)
    (hv : ∀ θ (j : Fin n), |logMean hs (-Arc.arc θ) j L - logMean hs (-Arc.arc θ) j M| ≤ B)
    (hu : ∀ θ (j : Fin n), MemLp (T.fluctuation hs (-Arc.arc θ) j) 2 (auxiliaryLaw n (Fin m)) ∧
      (∫ y, T.fluctuation hs (-Arc.arc θ) j y ^ 2 ∂auxiliaryLaw n (Fin m)) ≤ C^2) :
    let g := signal F s L - signal F s M
    MemLp g 2 D.ν ∧ lpNorm g 2 D.ν ≤ 4/R*(2*allowance n+(B+C)) := by
  intro g
  have ht := T.analytic_zero hs
  obtain ⟨hh,he⟩ := hC.cost hn hq hz hm T hi hw
  have hm' := (signal_measurable hf.measurable s L).sub (signal_measurable hf.measurable s M)
  have hg : MemLp g 2 D.ν := (memLp_two_iff_integrable_sq_norm hm'.aestronglyMeasurable).mpr hh
  have he' : lpNorm g 2 D.ν ^ 2 = duration n s L + duration n s M - 2*T.covariance :=
    (Clock.second_norm hg).trans he
  refine ⟨hg,normalized_boundary (s := lpNorm g 2 D.ν)
    (C := 2*allowance n+(B+C)) ht hr hn ?_ ?_⟩
  · exact (T.slope_energy hn).trans (congrArg (fun y => (1-((n:ℝ)^2)⁻¹)*y) he'.symm)
  intro θ _
  have hw' : ‖-Arc.arc θ‖ = 1 := by rw [norm_neg,Arc.arc_norm]
  have hW := boundary_value ht θ
  exact T.circle hs (-Arc.arc θ) hr hw' hc (hv θ) (hu θ) hW

theorem Classical.grid_cost (hC : Classical D.ν F Q) (hn : 1 < n) (hf : Regular D.ν F)
    (hq : Q.IsHermitian) (hz : trace Q = 0) (hm : trace (Q*Q) = n)
    (hp : ∀ t, Measurable (D.p t)) (hscale : ScaleLaw D) (hc : Clock.UnitCost D)
    (hfin : D.Finite) (hl : Law D n) (hcell : Segment.CellControl D n) (hd : Large n) (hx : x ∈ Icc (0:ℝ) 5)
    (hδ : Resolution S δ) (ha : Levels n x A) :
    let g := signal F P.s P.upper - signal F P.s P.lower
    let R := sharedRadius n
    MemLp g 2 D.ν ∧ lpNorm g 2 D.ν ≤
      4/R*(1.1*log (2*n) + R^2*A + 1.02*R*sharedCost n + meanError n*δ) := by
  intro g R
  have hs := P.small hd hδ
  have hr := (shared_geometry hd).1
  have hv : ∀ i ∈ P.upper, ∀ j ∈ P.lower, (P.s i).v ≠ (P.s j).v :=
    fun i hi j hj he => (List.nodup_append.mp P.order).2.2 i hi j hj (P.injective he)
  obtain ⟨T⟩ := Rectangle.exists_of_separated n P.order hv
  have hc₀ := sharedCost_nonneg hd
  have hh := hC.disk_reading hn hf hq hz hm T P.injective
    (fun i => ((P.width i).trans hδ.mesh).trans hd.fine.2.2.2.2) hs hr
    (B := sharedRadius n^2*A+meanError n*δ)
    (C := 1.02*sharedRadius n*sharedCost n) (by positivity)
    (P.mean hf hp hn hd ha hs)
    (fun θ j => hC.complete_grid P hn hf hq hz hm hp hscale hc hfin hl hcell hd hx hδ hs
      (w := -Arc.arc θ) (by rw [norm_neg,Arc.arc_norm]) j T)
  refine ⟨hh.1,hh.2.trans (mul_le_mul_of_nonneg_left ?_ (by change 0 ≤ 4/sharedRadius n; positivity))⟩
  have hv := Real.log_le_log hd.positive (show (n:ℝ) ≤ 2*n by linarith only [hd.positive])
  unfold allowance R
  linarith only [hv,hd.log_bound]

end Kpz.Profile.UniformColour.Certificate.Angular.RankOne
