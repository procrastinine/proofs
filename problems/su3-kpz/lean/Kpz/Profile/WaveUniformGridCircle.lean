import Kpz.Profile.WaveUniformGridRms
import Kpz.Profile.WaveUniformGridSplit
import Kpz.Profile.WaveUniformGridSecant

/-!
# A bound on every point of the circle

The independent Haar bases at the endpoints can be chosen after
both paths have been drawn. The two decompositions are evaluated on
this common space, which preserves the correlation of the readings.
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

namespace Rectangle

variable (T : Rectangle n s L M) (hs : ∀ i, Small R (s i)) (w : ℂ)

def reading (j : Fin n) (q : Auxiliary n (Fin m)) :=
  diagonalLog (QR.transport (rail hs L (T.map q.1) w) q.2.1.val) j -
    diagonalLog (QR.transport (rail hs M q.1 w) q.2.1.val) j

theorem reading_length (j : Fin n) {B C : ℝ} (hc : 0 ≤ C)
    (hm : |logMean hs w j L - logMean hs w j M| ≤ B)
    (hf : MemLp (T.fluctuation hs w j) 2 (auxiliaryLaw n (Fin m)))
    (he : (∫ y, T.fluctuation hs w j y ^ 2 ∂auxiliaryLaw n (Fin m)) ≤ C^2) :
    MemLp (T.reading hs w j) 2 (auxiliaryLaw n (Fin m)) ∧
      lpNorm (T.reading hs w j) 2 (auxiliaryLaw n (Fin m)) ≤ B+C := by
  have hh : T.reading hs w j = T.fluctuation hs w j +
      fun _ => logMean hs w j L - logMean hs w j M := by
    funext y
    simp only [reading,fluctuation,logCut,Pi.add_apply]
    abel
  rw [hh]
  refine ⟨hf.add (memLp_const _),(lpNorm_add_le hf (by norm_num)).trans ?_⟩
  rw [lpNorm_const (by norm_num) (by exact NeZero.ne _),probReal_univ,Real.one_rpow,mul_one,
    Real.norm_eq_abs,add_comm B]
  exact add_le_add (le_of_sq_le_sq ((real_second hf).trans_le he) hc) hm

theorem endpoints (hr : 0 < R) (hw : ‖w‖ = 1) :
    ∃ X Y : Factor (auxiliaryLaw n (Fin m)) n, Frame X n ∧ Frame Y n ∧
      ∀ᵐ y ∂auxiliaryLaw n (Fin m), ∃ Z : SquareMatrix n,
        relative hs L M T.map y.1 w = X.value y*Z*Y.value y ∧ Z.det ≠ 0 ∧
        stretchSq Z = ∑ j, (T.reading hs w j y)^2 := by
  let h := auxiliary_draw (n := n) (ι := Fin m)
  let g := T.intermediate h
  let A := side n hs L w
  let B := side n hs M w
  obtain ⟨X,hx,hX⟩ := h.corner A B (completeFlag n) T.distinct
  obtain ⟨Y,hy,hY⟩ := g.corner B A (completeFlag n) (T.order.perm.nodup T.distinct)
  refine ⟨Y,X.reverse,hy,hx.reverse,?_⟩
  filter_upwards [hX,hY,X.invertible,Y.invertible,T.relative_ae hs w h] with y h₁ h₂ h₃ h₄ he
  rw [← he]
  have hj : rail hs L y.1 w * rail hs M y.1 w =
      rail hs M (T.map y.1) w * rail hs L (T.map y.1) w := by
    rw [← rail_append,← rail_append,rail_reorder hs _ y.1 w T.order hr hw.le]
  exact quotient_split (A.det y.1) (B.det y.1) (B.det (T.map y.1))
    (A.det (T.map y.1)) hj (Square.Rotation.unit y.2.1) (Square.Rotation.unit y.2.2) h₁ h₂ h₃ h₄

theorem circle (hr : 0 < R) (hw : ‖w‖ = 1) {B C : ℝ} (hc : 0 ≤ C)
    (hm : ∀ j : Fin n, |logMean hs w j L - logMean hs w j M| ≤ B)
    (hf : ∀ j : Fin n, MemLp (T.fluctuation hs w j) 2 (auxiliaryLaw n (Fin m)) ∧
      (∫ y, T.fluctuation hs w j y ^ 2 ∂auxiliaryLaw n (Fin m)) ≤ C^2)
    (hW : ∀ i j, Measurable (fun y : Auxiliary n (Fin m) => relative hs L M T.map y.1 w i j)) :
    Integrable (fun y => stretchSq (relative hs L M T.map y.1 w)) (auxiliaryLaw n (Fin m)) ∧
      size (auxiliaryLaw n (Fin m)) (fun y => relative hs L M T.map y.1 w) ≤
        (2*allowance n+(B+C))*√n := by
  obtain ⟨X,Y,hX,hY,he⟩ := T.endpoints hs w hr hw
  have hb := (abs_nonneg _).trans (hm ⟨0,NeZero.pos n⟩)
  have hh j := T.reading_length hs w j hc (hm j) (hf j).1 (hf j).2
  exact factor_length (NeZero.pos n) X Y hX hY (T.reading hs w) (fun j => (hh j).1)
    (add_nonneg hb hc) (fun j => (hh j).2) hW he

end Rectangle

end Kpz.Profile.UniformColour.Certificate.Angular.RankOne
