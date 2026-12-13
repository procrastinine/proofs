import Kpz.Profile.WaveUniformGridReach
import Kpz.Profile.WaveUniformAngularInput

/-!
# The last vertex of a finite comparison grid

The two extra edges are controlled by their individual variances.
At the last vertex a common change of order identifies the
difference with the two readings at a corner of the rectangle.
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


variable (hs : ∀ i, Small R (s i)) (w : ℂ) (j : Fin n)

def Rectangle.fluctuation (T : Rectangle n s L M) (q : Auxiliary n (Fin m)) :=
  logCut hs w j L (T.map q.1,q.2.1) - logCut hs w j M (q.1,q.2.1)

theorem Rectangle.centered (T : Rectangle n s L M)
    (hi : Function.Injective fun i => (s i).v) (hr : 0 < R) (hw : ‖w‖ = 1) :
    let h := auxiliary_draw (n := n) (ι := Fin m)
    MemLp (T.fluctuation hs w j) 2 (auxiliaryLaw n (Fin m)) ∧
    (∫ x, T.fluctuation hs w j x ^ 2 ∂auxiliaryLaw n (Fin m)) =
      ‖h.point hs hi w j L - h.point hs hi w j M‖^2 := by
  intro h
  have h₁ := ((T.intermediate h).logCut_section hs w j L []
    (by simpa using T.distinct.of_append_left)).1
  have h₂ := (h.logCut_section hs w j M [] (by simpa using T.distinct.of_append_right)).1
  simp only [List.append_nil,logCut_nil,sub_zero] at h₁ h₂
  have hm : MemLp (T.fluctuation hs w j) 2 (auxiliaryLaw n (Fin m)) := h₁.sub h₂
  refine ⟨hm,?_⟩
  have hd : ((L++M)++[]).Nodup := by simpa using T.distinct
  let G := Visit.path n hi hd
  have hm' : AEStronglyMeasurable (fun x => T.fluctuation hs w j x ^ 2)
      ((auxiliaryLaw n (Fin m)).map (fun x => (G.change x.1,x.2.1,x.2.2))) := by
    rw [show (auxiliaryLaw n (Fin m)).map (fun x => (G.change x.1,x.2.1,x.2.2)) =
      auxiliaryLaw n (Fin m) from (G.draw h).map_eq]
    exact hm.integrable_sq.aestronglyMeasurable
  have hv := integral_map (G.draw h).measurable.aemeasurable hm'
  rw [(G.draw h).map_eq] at hv
  rw [h.point_sq,hv]
  refine integral_congr_ae (.of_forall fun x => ?_)
  have he := vertex_across hs hi w j hr hw.le T hd G (x.1,x.2.1)
  simp only [edgeGap,List.append_nil] at he
  exact congrArg (· ^ 2) he.symm

private lemma triple {E : Type*} [NormedAddCommGroup E] {a b c d : E} {R C : ℝ}
    (hab : ‖a-b‖ ≤ R*C / 100) (hbc : ‖b-c‖ ≤ R*C) (hdc : ‖d-c‖ ≤ R*C / 100) :
    ‖a-d‖ ≤ 1.02*R*C := by
  rw [norm_sub_rev] at hdc
  simp only [← dist_eq_norm] at hab hbc hdc ⊢
  linarith only [hab,hbc,hdc,dist_triangle a b c,dist_triangle a c d]

variable {S : Sampling n x} (P : BoardAt D F n S δ)

theorem Classical.complete_grid (hC : Classical D.ν F Q) (hn : 1 < n) (hf : Regular D.ν F)
    (hq : Q.IsHermitian) (hz : trace Q = 0) (hm : trace (Q*Q) = n)
    (hp : ∀ t, Measurable (D.p t)) (hscale : ScaleLaw D) (hc : Clock.UnitCost D)
    (hfin : D.Finite) (hl : Law D n) (hcell : Segment.CellControl D n) (hd : Large n) (hx : x ∈ Icc (0:ℝ) 5)
    (hδ : Resolution S δ)
    (hsmall : ∀ i, Small (sharedRadius n) (P.s i)) {w : ℂ} (hw : ‖w‖ = 1)
    (j : Fin n)
    (T : Rectangle n P.s (P.L++steps P.A S.r) (P.M++steps P.B S.r)) :
    MemLp (T.fluctuation hsmall w j) 2 (auxiliaryLaw n (Fin P.count)) ∧
    (∫ y, T.fluctuation hsmall w j y ^ 2 ∂auxiliaryLaw n (Fin P.count)) ≤
      (1.02*sharedRadius n*sharedCost n)^2 := by
  obtain ⟨hr,hv,hh⟩ := shared_geometry hd
  let h := auxiliary_draw (n := n) (ι := Fin P.count)
  have hu := hC.diagonal P hn hf hq hz hm hp hscale hc hfin hl hcell hd hx hδ hsmall hw j h
  have h₁ := T.centered hsmall w j P.injective hr hw
  refine ⟨h₁.1,h₁.2.trans_le (pow_le_pow_left₀ (norm_nonneg _) (triple ?_ hu ?_) _)⟩
  · apply le_of_sq_le_sq _ (div_nonneg (mul_nonneg hr.le (sharedCost_nonneg hd)) (by norm_num))
    rw [h.comparable hsmall P.injective w j hr hw.le _ _ T.distinct.of_append_left]
    refine ((P.lastA.toLeg.ordinary hsmall hr hw hn j hh (hδ.mesh.trans hv) ?_
      hδ.motion).1).trans (short_cost hd hx)
    rw [abs_of_pos hd.fine.1]
    exact hv
  apply le_of_sq_le_sq _ (div_nonneg (mul_nonneg hr.le (sharedCost_nonneg hd)) (by norm_num))
  rw [h.comparable hsmall P.injective w j hr hw.le _ _ T.distinct.of_append_right]
  refine ((P.lastB.toLeg.ordinary hsmall hr hw hn j hh (hδ.mesh.trans hv) ?_
    hδ.motion).1).trans (short_cost hd hx)
  exact le_of_eq (abs_of_nonneg (hd.fine.1.le.trans hv))

end Kpz.Profile.UniformColour.Certificate.Angular.RankOne
