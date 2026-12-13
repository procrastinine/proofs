import Kpz.Headline.TraceDyadicCost
import Kpz.Headline.TraceSliceCompare
import Kpz.Headline.TraceShift

/-!
# Successive scales and the comparison at the initial width

The common spatial factor can be kept at either neighbouring width.
For a window centred away from the origin, translating the field
moves the window back to the origin and shifts only the common factor.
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


namespace Comparison

open Kpz.Profile.Cut.JointRows

open Correlation Kpz.Transport

variable {G : Ω → Fin (d-1) → ℝ × ℝ → ℂ} {e c h x t M : ℝ} {C : Cutoff}

omit [MeasurableSpace Ω] [NeZero d] [NeZero (d-1)] in
lemma shift_zero (G : Ω → Fin (d-1) → ℝ × ℝ → ℂ) :
    shiftedField G 0 = G := by
  funext y i z
  simp [shiftedField]

omit [MeasurableSpace Ω] [NeZero d] [NeZero (d-1)] in
lemma shift_cancel (G : Ω → Fin (d-1) → ℝ × ℝ → ℂ) (h : ℝ) :
    shiftedField (shiftedField G h) (-h) = G := by
  funext y i z
  simp [shiftedField]

variable [SFinite D.ν] (hf : Version D F G) (hi : Isometry D G Q)
  (hJ : ∀ᵐ k ∂brillouin, J.Good k) (hc : Regular C d) (hC : Derivatives C)
  (hd : 10^250 ≤ d) (hk : 0 ≤ c) (hh : h < 1/4) (hd' : h ≤ 1/(16*(d:ℝ))) (hM : 1 ≤ M) (hm : M ≤ 1/h)

include hf hi hJ hc hC hd hk hh hd' hM hm
variable (he : 0 < e) (he' : 2*e ≤ h)
  (hx : |x| ≤ 2/e) (ht : |t| ≤ 1)
include he he' hx ht

lemma StepBound.cost_bound (hs : StepBound J C c h M x t) (r : Option (Slice e)) :
    let H := (r.map fun z => z.classical C G).getD 1
    |total D.ν (signal C G (2*e) x t * H) -
      total D.ν (signal C G e x t * H)| ≤
      8*cost d c h M/factor h e := by
  let s : Slice e := ⟨2*e,x,t,0,by positivity,by linarith,he'.trans_lt hh,hx,ht,by norm_num⟩
  let u : Slice e := ⟨e,x,t,0,he,le_rfl,by linarith,hx,ht,by norm_num⟩
  obtain ⟨N,hn,hφ⟩ := hs e he he'
  have hh' : e ≤ h := by linarith
  have hz := he.trans_le hh'
  have hb := band_range he hh' hM hm
  have hr : 0 ≤ rate d c h e := by unfold rate; positivity
  have hp : s.penalty d+u.penalty d ≤ 3*(10^10*d*e) := by
    have h₁ := s.local_penalty he le_rfl (by simp [s,he.le]) d
    have h₂ := u.local_penalty he (by change e ≤ _; linarith) (by simp [u,he.le]) d
    linarith only [h₁,h₂,show 0 ≤ (10:ℝ)^10*d*e by positivity]
  have hu := cost_local (one hd) hk he hh' (by linarith) hM hp
  cases r with
  | none =>
    have H := s.compare J hf hc hC hd he hn (hh'.trans hd') hi hJ hb.1 hb.2 hr u hφ
    rw [add_assoc (rate _ _ _ _)] at H
    simpa only [Slice.classical,s,u,shift_zero,Option.map_none,Option.getD_none,mul_one]
      using H.trans hu
  | some r =>
    have H := s.with_other J hf hc hC hd he hn (hh'.trans hd') hi hJ hb.1 hb.2 hr u r hφ
    rw [add_assoc (rate _ _ _ _)] at H
    simpa only [Slice.classical,s,u,shift_zero,Option.map_some,Option.getD_some]
      using H.trans hu

end Comparison
end Kpz.Headline.Static
