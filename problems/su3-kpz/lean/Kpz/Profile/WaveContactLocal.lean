import Kpz.Profile.WaveContactDecay
import Kpz.Profile.WavePenalty

/-!
# Uniform chord estimates on a momentum fibre

The local moment bound first gives a chord estimate at prescribed
shifts. Separability of the rapidity and shift parameters then gives
a common set of full measure in momentum. The shifts may be chosen
after fixing a momentum in that set.
-/

noncomputable section

open Filter Topology Matrix MeasureTheory ProbabilityTheory Kpz.Lax Kpz.CurrentBound
  Kpz.Rows Kpz.Rows.Gate Kpz.Setting Kpz.Fibre Kpz.Transport Kpz.ZeroMomentum
open scoped InnerProductSpace ComplexConjugate ProbabilityTheory ENNReal

namespace Kpz.Profile.Cut

open Real Set

variable {d : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ}
  {Ω : Type*} [MeasurableSpace Ω] {κ : Kernel ℝ Ω}


open Kpz.LaxFamily Scatter Scatter.RectangleModule

variable {n : ℕ} {S : Kpz.LaxFamily.Setting n d} {hS : IsDefiningSU S}
  {Q : Matrix (Fin d) (Fin d) ℂ}


namespace JointRows
namespace Continuation

variable {J : JointRows hS q Q κ} (A : J.Continuation)


variable [IsMarkovKernel κ]

open Angle Smear

lemma contact_at (hJ : J.Physical) (hq : trace q = 0)
    {i : RowIndex d} (hs : d ≤ i.2+1) {δ : ℝ} (hD : LocalDifference Q i δ)
    (u x y : ℝ) (hx : 0 ≤ x) (hxy : x < y) (hy : y < 1) (hδ : y-x ≤ δ) :
    let s := (i.2:ℝ)+1
    ∀ᵐ k ∂brillouin, Dk k^2 ≤ contactRate s u →
      ChordBound (κ k) (fun w => A.H (k,w) i u)
        (7*10^14 * contactFactor d s u (Dk k) * (log (2*s)*(y-x)^2+Angle.ratio x y^2))
        x y := by
  intro s
  have hd : (2:ℝ) ≤ d := by exact_mod_cast S.two_le
  have hs' : 2 ≤ s := by unfold s; exact_mod_cast S.two_le.trans hs
  have hL := zero_lt_one.trans_le (contact_log hs')
  have hx' := interior_parameter (t := x) ⟨hx,hxy.trans hy⟩
  have hy' := interior_parameter (t := y) ⟨hx.trans hxy.le,hy⟩
  have hr := contactRate_mem hs' u
  have he := A.chord_bound hJ hq i u x y hx' hy' hr.1 hr.2
    (A.contact_decay hJ hq hs hD u x y hx hxy hy hδ)
  filter_upwards [he] with k hk h
  have hh := hk h
  simp only [A.chord_norm _ i u hx' hy'] at hh
  refine ⟨hh.1,hh.2.trans ?_⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (contact_price hd hs' u (Dk k))
    (by positivity : 0 ≤ log (2*s)*(y-x)^2+Angle.ratio x y^2))
  unfold s
  exact le_of_eq (by ring)

private abbrev ShiftPair (δ : ℝ) :=
  {p : Ico (0:ℝ) 1 × Ico (0:ℝ) 1 // (p.1:ℝ) < p.2 ∧ (p.2:ℝ)-p.1 ≤ δ}

theorem contact_local (hJ : J.Physical) (hq : trace q = 0)
    {i : RowIndex d} (hs : d ≤ i.2+1) {δ : ℝ} (hD : LocalDifference Q i δ) :
    let s := (i.2:ℝ)+1
    ∀ᵐ k ∂brillouin, ∀ u : ℝ, Dk k^2 < contactRate s u →
      LocalChord (κ k) (fun w => A.H (k,w) i u)
        (7*10^14 * contactFactor d s u (Dk k)) (log (2*s)) δ := by
  intro s
  have hs' : 2 ≤ s := by unfold s; exact_mod_cast S.two_le.trans hs
  have hL := zero_lt_one.trans_le (contact_log hs')
  let Y := ℝ × ShiftPair δ
  let x := fun r : Y => (r.2.val.1:ℝ)
  let y := fun r : Y => (r.2.val.2:ℝ)
  let f := fun (k : ℝ) (r : Y) (w : Ω) =>
    ‖Angle.unit (A.H (k,w) i r.1 (y r))-Angle.unit (A.H (k,w) i r.1 (x r))‖^2
  let B := fun (k : ℝ) (r : Y) => 7*10^14*contactFactor d s r.1 (Dk k) *
    (log (2*s)*(y r-x r)^2+Angle.ratio (x r) (y r)^2)
  let U := fun k : ℝ => {r : Y | Dk k^2 < contactRate s r.1}
  have hm (k : ℝ) (r : Y) : Measurable (f k r) := by
    have h (t : ℝ) : Measurable (fun w => A.H (k,w) i r.1 t) :=
      (A.measurable_H i r.1 t).comp measurable_prodMk_left
    have hu : Continuous Angle.unit := by unfold Angle.unit; fun_prop
    exact ((hu.measurable.comp (h _)).sub (hu.measurable.comp (h _))).norm.pow_const _
  have hc (k : ℝ) (w : Ω) : Continuous (fun r => f k r w) := by
    have hu : Continuous Angle.unit := by unfold Angle.unit; fun_prop
    have h₁ : Continuous (fun r : Y => (r.1,r.2.val.1)) := by unfold Y; fun_prop
    have h₂ : Continuous (fun r : Y => (r.1,r.2.val.2)) := by unfold Y; fun_prop
    have h := hu.comp (A.shift_continuous (k,w) i)
    exact ((h.comp h₂).sub (h.comp h₁)).norm.pow _
  have hb (k : ℝ) : Continuous (B k) := by
    have hn (r : Y) : 2-x r-y r ≠ 0 := by
      unfold x y
      linarith [r.2.val.1.property.2,r.2.val.2.property.2]
    unfold B contactFactor Angle.ratio x y Y at *
    fun_prop (disch := exact hn _)
  have hu (k : ℝ) : IsOpen (U k) := by
    have hn (r : Y) : 20096*(1+55*log (2*s))*(s+|r.1|)^2 ≠ 0 := by positivity
    exact isOpen_lt continuous_const (by unfold contactRate; fun_prop (disch := exact hn _))
  have he (r : Y) :
      ∀ᵐ k ∂brillouin, r ∈ U k → Integrable (f k r) (κ k) ∧ ∫ w, f k r w ∂κ k ≤ B k r := by
    filter_upwards [A.contact_at hJ hq hs hD r.1 (x r) (y r) r.2.val.1.property.1
      r.2.property.1 r.2.val.2.property.2 r.2.property.2] with k hk hk'
    exact hk (le_of_lt hk')
  filter_upwards [simultaneous_bound (μ := brillouin) (fun k => κ k) f B U hm
    (fun _ _ _ => sq_nonneg _) hc hb hu he] with k hk u hr x y hx hxy hy hδ
  exact hk (u,⟨(⟨x,hx,hxy.trans hy⟩,⟨y,hx.trans hxy.le,hy⟩),hxy,hδ⟩) hr

end Continuation
end JointRows
end Kpz.Profile.Cut
