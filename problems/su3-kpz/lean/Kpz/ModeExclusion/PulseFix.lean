import Kpz.ModeExclusion.PulseSelect

/-!
# Simultaneous comparison with real time by a deterministic word
-/
noncomputable section
open Filter Topology MeasureTheory Real Set
open Kpz.Profile Kpz.Profile.Scatter Kpz.Profile.Scatter.Cell Kpz.LaxFamily
open scoped NNReal ENNReal

namespace Kpz.ModeExclusion.Quantum

variable {d n k m : ℕ} {S : Kpz.LaxFamily.Setting n d}
    {N b v ε δ C H B t s : ℝ} {c : Cutoff} {J : ℕ}

open Kpz.ModeExclusion.Poisson Kpz.Fibre
open RectangleModule Kpz.Rows Kpz.Setting
set_option maxRecDepth 4096
variable [NeZero d] [NeZero (d-1)] {hS : IsDefiningSU S}
  {a b₀ : ℕ} {hb : UniformBounds c d B} {hs : 4 < s}

open Microscopic
variable {P w L M : ℕ}


set_option maxHeartbeats 400000 in
theorem fixed_word (hS : IsDefiningSU S) (hb : UniformBounds c d B) (hs : 4 < s)
    {u C : ℝ} (hn : 0 < N) (hk : N^2/k ≤ 4*u)
    {X Y : Fin n → Hs d} {Z : Hs d}
    (hd : displacement hS hb hs N t Z ≤ C/s)
    (hx : ∀ i, testError hS hb hs N t k (X i) ≤ testBound S s N k)
    (hy : ∀ i, testError hS hb hs N t k (Y i) ≤ testBound S s N k) :
    let W := C+64*n*S.V.cT*u
    ∃ T : Hs d →L[ℂ] Hs d, ∃ h : Regular T, h.Multiplicative ∧ ShComm T ∧
      ‖observe d (T Z - Z)‖ ≤ W/s ∧
      (∀ i, ‖U (N^3*t) (spread k (X i)) - T (spread k (X i))‖ ≤ √W*N/s^33) ∧
      (∀ i, ‖U (N^3*t) (spread k (Y i)) - T (spread k (Y i))‖ ≤ √W*N/s^33) := by
  intro W
  let ρ := spinLaw d hb.one s t
  let μ := sampleLaw ρ.mass (ρ.normalize : Measure (Cell.Mark d))
  let F := ensemble hS c hs N t
  let E := fun p : Sample (Cell.Mark d) => ‖observe d (F.transform (rows p.1 p.2) Z-Z)‖
  let q := testBound S s N k
  obtain ⟨p,h₁,h₂⟩ := sample_select (μ:=μ) (w:=s^65/N^2)
    (X:=E) (Y:=fun i => F.motion N t (spread k (X i)))
    (Z:=fun i => F.motion N t (spread k (Y i))) (p:=C/s) (q:=q)
    (by positivity) (fun _ => norm_nonneg _) (fun _ _ => sq_nonneg _) (fun _ _ => sq_nonneg _)
    (transform_integrable hS hb hs N t Z) (fun i => motion_integrable hS hb hs N t _)
    (fun i => motion_integrable hS hb hs N t _) hd hx hy
  have hc := choice_cost S (C:=C) hs hn hk
  let l := rows p.1 p.2
  have hr := F.valid_word l
  exact ⟨_,hr.regular,hr.multiplicative,hr.shifts,h₁.trans hc,
    fun i => choice_scale hs hn ((h₂ i).1.trans hc),
    fun i => choice_scale hs hn ((h₂ i).2.trans hc)⟩

end Kpz.ModeExclusion.Quantum

