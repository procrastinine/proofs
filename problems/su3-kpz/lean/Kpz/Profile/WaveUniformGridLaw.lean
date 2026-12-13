import Kpz.Profile.WaveUniformGridBudget
import Kpz.Profile.WaveUniformReadings

/-!
# The cell price from measured spatial phases

A list reading a spatial segment has the exact duration, with
widths and position errors controlled by a mesh. Its phase need
only approximate the requested displacement in second mean.
-/

noncomputable section

open Matrix Real MeasureTheory Kpz.Profile.Scatter
open scoped Matrix.Norms.L2Operator

namespace Kpz.Profile.UniformColour.Certificate.Angular.RankOne

open Square.Rotation Groups

variable {n m : ℕ} [NeZero n] {Ω : Type*} [MeasurableSpace Ω] {D : Cut Ω}
  {F : Ω → ℝ × ℝ → ℂ} {Q : SquareMatrix n} {s : Fin m → RowLabel} {L M : List (Fin m)}
  {δ ε a b h t u R q l : ℝ}

structure Passage (D : Cut Ω) (F : Ω → ℝ × ℝ → ℂ) (n : ℕ)
    (s : Fin m → RowLabel) (L : List (Fin m)) (a t δ ε : ℝ) : Prop
    extends Leg n s L a t δ where
  close : Close D.ν (signal F s L) (displacement D a t) ε

lemma Classical.cell_read (hC : Classical D.ν F Q) (hn : 1 < n) (hf : Regular D.ν F)
    (hq : Q.IsHermitian) (hz : trace Q = 0) (hm : trace (Q*Q) = n)
    (hi : Function.Injective fun i => (s i).v) (hw : ∀ i, (s i).r ≤ 1)
    (T : Rectangle n s L M)
    (hh : Passage D F n s L h t δ ε) (h₀ : Passage D F n s M 0 t δ ε)
    (ht : 0 < t) (hu : 0 ≤ u) (he : ε^2 ≤ t*u*l^2)
    (hp : lpNorm (displacement D h t - displacement D 0 t) 2 D.ν ^ 2 ≤ 16384*t*u*l^2) :
    duration n s L + duration n s M - 2*T.covariance ≤ 20000*t*u*l^2 := by
  obtain ⟨h₁,h₂⟩ := hC.cost hn hq hz hm T hi hw
  have h₃ := (signal_measurable hf.measurable s L).sub (signal_measurable hf.measurable s M)
  have h₄ := (memLp_two_iff_integrable_sq_norm h₃.aestronglyMeasurable).mpr h₁
  have h₅ := ((hh.close.sub h₀.close).compare h₄).2
  rw [← (Clock.second_norm h₄).trans h₂]
  exact close_cell h₅ hp he ht hu

variable {Ξ : Type*} [MeasurableSpace Ξ] {μ : Measure Ξ} [IsProbabilityMeasure μ]
  {p : Ξ → Fin m → Line n} {U V : Ξ → RotationGroup n}

theorem Classical.grid (hC : Classical D.ν F Q) (hn : 1 < n) (hf : Regular D.ν F)
    (hq : Q.IsHermitian) (hz : trace Q = 0) (hm : trace (Q*Q) = n)
    (hi : Function.Injective fun i => (s i).v) (hw₀ : ∀ i, (s i).r ≤ 1)
    (hs : ∀ i, Small R (s i)) (hr : 0 < R) {w : ℂ} (hw : ‖w‖ = 1)
    (j : Fin n) (hμ : Draw μ p U V)
    (A B : ℕ → List (Fin m)) {k r : ℕ} (hd : (corner A B k k).Nodup)
    (hA : ∀ i < k, Passage D F n s (A i) h t δ ε)
    (hB : ∀ i < k, Passage D F n s (B i) 0 t δ ε)
    (hh : 0 < h) (ht : 0 < t) (hu : 0 ≤ u) (hl : 1 ≤ l)
    (hh₁ : 6*R*(2*h) ≤ 1) (hh₂ : h^2 ≤ t) (hδ : δ ≤ h)
    (hδ₁ : 64*δ^2*R^2*n*((n:ℝ)+1) ≤ 1) (hδ₂ : δ^2*n*((n:ℝ)+1) ≤ t)
    (he : ε^2 ≤ t*u*l^2)
    (hp : lpNorm (displacement D h t - displacement D 0 t) 2 D.ν ^ 2 ≤ 16384*t*u*l^2)
    (hR : R^2*t ≤ 2*b) (hb : u ≤ b)
    (h₁ : 0 ≤ q) (h₂ : 6000*b*l^2 ≤ q^2) (hk : r+⌊r*q⌋₊+1 ≤ k) :
    ‖hμ.point hs hi w j (steps A r) - hμ.point hs hi w j (steps B r)‖^2 ≤
      16*R^2/n*t*r*(16*q) := by
  have ha : |h| ≤ h := le_of_eq (abs_of_pos hh)
  have h₀ : |(0:ℝ)| ≤ h := by simpa using hh.le
  refine point_length hs hi w j hμ hr hw.le hn A B hd (H := 288*R^2*t)
    (c := (response R 0 w).re)
    (fun i h => (hA i h).toLeg.ordinary hs hr hw hn j hh₁ hδ ha hδ₁)
    (fun i h => (hB i h).toLeg.ordinary hs hr hw hn j hh₁ hδ h₀ hδ₁)
    (fun a h₃ a' h₄ T => ?_) (by positivity) h₁ hk
  refine cell_total (Nat.one_le_cast.mpr hn.le) hr ht hu hl (response_zero hr hw)
    ((hA a h₃).toLeg.frozen hs hr hw hh₁ hh₂ hδ ha hδ₂)
    ((hB a' h₄).toLeg.frozen hs hr hw hh₁ hh₂ hδ h₀ hδ₂)
    ?_ hR hb h₂
  exact hC.cell_read hn hf hq hz hm hi hw₀ T (hA a h₃) (hB a' h₄) ht hu he hp

end Kpz.Profile.UniformColour.Certificate.Angular.RankOne
