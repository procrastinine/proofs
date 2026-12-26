import Kpz.ThermalCorrected.SingleRow

/-!
# From a linear response coefficient to a uniform lower test

When the coefficient is nonzero, first fix a sufficiently small
rapidity ratio. The wave number can then vary throughout an interval
of width proportional to the inverse square of the spin size.
-/

noncomputable section

open Matrix MeasureTheory Filter Finset Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Setting
open Kpz.Singlet Kpz.Rows Kpz.Yangian Kpz.ThermalState Kpz.ThermalTransport.Auxiliary
open scoped Topology InnerProductSpace ComplexConjugate Matrix.Norms.L2Operator

namespace Kpz.ThermalTransport.FiniteRow

variable {d n N r : ℕ} [NeZero d] {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]
    {η : Bond d} {B β t v C ρ : ℝ}

open Weighted Kpz.ThermalCurrent Kpz.Yangian.Corrected.Window

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {q : One d}

/-- Accuracy needed for a spin of size s and rapidity s/a. Only
the quadratic remainder is required uniformly as a tends to zero. -/
def LinearResponse (η : Bond d) (q : One d) (β u : ℝ) (field : Option (One d) := none) : Prop :=
  ∃ D δ : ℝ, 0 < D ∧ 0 < δ ∧ ∀ a : ℝ, 0 < a → a ≤ δ →
    ∃ B C w : ℝ, 0 < C ∧ 0 < w ∧ ∀ᶠ s : ℕ in atTop, ∀ k : ℝ, |k| *(s:ℝ)^2 ≤ w →
    ∃ R : SingleRow η q B k s (s^4) ((s^4)^4), R.Preserves field ∧ R.sizeSq β field ≤ (C*(s:ℝ)^2)^2 ∧
      |(R.pair β field).re - ((s:ℝ)+2)*a*u| ≤ D*s*a^2 + C*(1+|k| *(s:ℝ)^3)

private theorem slope {u a D s A C k p : ℝ} (ha : 0 < a)
    (hd : D*a ≤ |u|/4) (he : A = a* |u| /4)
    (hs : 0 ≤ s) (hc : 0 < C) (hcs : C ≤ A*s) (hk : |k| *s^2 ≤ A/C)
    (hp : |p - (s+2)*a*u| ≤ D*s*a^2 + C*(1+|k| *s^3)) :
    A*s ≤ |p| := by
  have hd' : D*s*a^2 ≤ A*s := by
    rw [he]
    convert mul_le_mul_of_nonneg_right hd (by positivity : 0 ≤ s*a) using 1 <;> ring
  have hc' : C*(1+|k| *s^3) ≤ 2*A*s := by
    have h₀ := mul_le_mul_of_nonneg_right ((le_div_iff₀ hc).mp hk) hs
    linarith
  have hh := abs_sub_abs_le_abs_sub ((s+2)*a*u) p
  rw [abs_sub_comm,abs_mul,abs_mul,abs_of_pos ha,abs_of_nonneg (by linarith : 0 ≤ s+2)] at hh
  have h₀ : s*a*|u| = 4*A*s := by rw [he];ring
  linarith [mul_nonneg ha.le (abs_nonneg u)]

theorem LinearResponse.large {field : Option (One d)} {u : ℝ} (h : LinearResponse η q β u field) (hc : η.Conserves q)
    (hu : u ≠ 0) : LargeWaves η q β field := by
  obtain ⟨D,δ,hD,hδ,h⟩ := h
  let a := min δ (|u|/4 / D)
  have ha : 0 < a := lt_min hδ (by positivity)
  have hd : D*a ≤ |u|/4 := (le_div_iff₀' hD).mp (min_le_right ..)
  let A := a* |u| /4
  have hA : 0 < A := by unfold A; positivity
  obtain ⟨B,C,w,hC,hw,hs⟩ := h a ha (min_le_left ..)
  refine ⟨B,max C (8*‖q‖),A,min w (A/C),hC.trans_le (le_max_left ..),hA,
    lt_min hw (by positivity),?_⟩
  filter_upwards [hs,eventually_ge_atTop 1,
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_ge_atTop (C/A))]
      with s hs h₀ hh
  intro k hk
  obtain ⟨R,hv,hr,hp⟩ := hs k (le_min_iff.mp hk).1
  exact R.large hv hc (by positivity) hC hr
    (slope ha hd rfl (by positivity) hC ((div_le_iff₀' hA).mp hh) (le_min_iff.mp hk).2 hp)

end Kpz.ThermalTransport.FiniteRow
