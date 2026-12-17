import Kpz.ModeExclusion.Intervals

/-!
# Changing the initial height on a block

A change of the initial noise on [0,r] adds a constant to the height
on each of the two exterior half-lines. Provided both variational
problems stay near their remote endpoints, the same constant is added
at the two endpoints and cancels out of the increment. Least upper
bounds suffice, so no measurable argmax is required.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Finset

namespace Kpz.ModeExclusion

open scoped ENNReal NNReal RealInnerProductSpace

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X Y : Ω → ℝ}
variable {r : ℝ≥0}

variable {F G : Ω → ℝ → ℝ} {C D : ℝ}


namespace Growth

def endpoint (x r : ℝ) (e : Bool) := if e then x + r else x

def score (B S : ℝ → ℝ) (z l a s : ℝ) := B (z + l*s) + a * (S s - s^2)

def remoteLow (F : ℝ → ℝ) (R : ℝ) := ∀ s, R ≤ |s| → F s < F 0

lemma shifted_sup_le {f g : ℝ → ℝ} {u v c R : ℝ} (hr : 0 < R)
    (hf : IsLUB (Set.range f) u) (hg : IsLUB (Set.range g) v)
    (h : ∀ s, |s| < R → g s = f s + c) (hl : remoteLow g R) :
    v ≤ u + c := by
  apply hg.2
  rintro _ ⟨s,rfl⟩
  by_cases hs : |s| < R
  · rw [h s hs]
    exact add_le_add_left (hf.1 ⟨s,rfl⟩) _
  · refine (hl s (not_lt.mp hs)).le.trans ?_
    rw [h 0 (by simpa using hr)]
    exact add_le_add_left (hf.1 ⟨0,rfl⟩) _

lemma shifted_sup {f g : ℝ → ℝ} {u v c R : ℝ} (hr : 0 < R)
    (hf : IsLUB (Set.range f) u) (hg : IsLUB (Set.range g) v)
    (h : ∀ s, |s| < R → g s = f s + c)
    (hl : remoteLow f R) (hl' : remoteLow g R) :
    v = u + c := by
  have hh : ∀ s, |s| < R → f s = g s + (-c) := fun s hs => by rw [h s hs]; abel
  exact le_antisymm (shifted_sup_le hr hf hg h hl')
    (by linarith [shifted_sup_le hr hg hf hh hl])

lemma agreement {B B' : ℝ → ℝ} {S : Bool → ℝ → ℝ} {u v : Bool → ℝ}
    {x r R l a : ℝ} (hr : 0 ≤ r) (hR : 0 < R) (hl : 0 ≤ l) (hx : 2*r ≤ |x|)
    (hd : 2*l*R ≤ |x|)
    (hout : ∃ h k, (∀ y ≤ 0, B' y = B y + h) ∧ (∀ y ≥ r, B' y = B y + k))
    (hf : ∀ e, IsLUB (Set.range (score B (S e) (endpoint x r e) l a)) (u e))
    (hg : ∀ e, IsLUB (Set.range (score B' (S e) (endpoint x r e) l a)) (v e))
    (h : ∀ e, remoteLow (score B (S e) (endpoint x r e) l a) R)
    (h' : ∀ e, remoteLow (score B' (S e) (endpoint x r e) l a) R) :
    v true - v false = u true - u false := by
  obtain ⟨b,c,hb,hc⟩ := hout
  let k := if 0 ≤ x then c else b
  have H (e : Bool) : v e = u e + k := by
    refine shifted_sup hR (hf e) (hg e) (fun s hs => ?_) (h e) (h' e)
    have hs' := abs_lt.mp hs
    have lo := mul_le_mul_of_nonneg_left hs'.1.le hl
    have hi := mul_le_mul_of_nonneg_left hs'.2.le hl
    have hbds : x ≤ endpoint x r e ∧ endpoint x r e ≤ x+r := by
      cases e <;> simp [endpoint,hr]
    have he : B' (endpoint x r e + l*s) = B (endpoint x r e + l*s) + k := by
      unfold k
      split
      · rename_i hp
        rw [abs_of_nonneg hp] at hx hd
        exact hc _ (by linarith)
      · rename_i hp
        rw [abs_of_neg (lt_of_not_ge hp)] at hx hd
        exact hb _ (by linarith)
    unfold score
    rw [he]
    ring
  rw [H,H]
  abel

theorem localize {S : Ω → ℝ → ℝ} {v : ℝ≥0} {z l a R : ℝ}
    (ha : 0 < a) (hc : 0 ≤ C) (hR : 1 ≤ R)
    (hb : BrownianControl μ (fun ω s => (F ω (z+l*s)-F ω z)/a) v C)
    (hs : UnitControl μ S C) :
    ∃ E : Set Ω, MeasurableSet E ∧
      R^12 * μ.real E ≤ excursion (2^9 * (2*splitCost v C + 2^9*(2*C+C))) ∧
      ∀ᵐ ω ∂μ, ω ∉ E → remoteLow (score (F ω) (S ω) z l a) R := by
  obtain ⟨E,hm,he,hh⟩ := ((hb.envelope hc).add (hs.centered hc)).remote hR
  refine ⟨E,hm,he,?_⟩
  filter_upwards [hh] with ω hω hw s h
  have he' := hω hw s h
  rw [← lt_sub_iff_add_lt,div_lt_iff₀ ha] at he'
  unfold score
  simp only [mul_zero,add_zero]
  linarith

end Growth
end Kpz.ModeExclusion
