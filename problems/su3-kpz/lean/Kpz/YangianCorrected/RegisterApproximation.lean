import Kpz.YangianCorrected.RegisterSeries

/-!
# Analytic interval matrices from a finite Cartesian test

The register is the symmetric power of the doublet. The joint
physical spin may be reducible. All variation parameters in a
fixed interval can range up to the square root of the register
size, with a common truncation order and uniform error.
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.Yangian Kpz.ThermalState.Fusion Kpz.ThermalVertex
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.Yangian.Corrected.Symmetric

open Fundamental
variable {α : Type} [Fintype α] [DecidableEq α]
variable {s : ℕ} {q j : Triple (Mat α)} {M : ℕ → Block (Mat α)}

open Filter
variable {p : ℕ} {D : ℝ}

def trial (M : ℕ → Block (Mat α)) (p s : ℕ) (z : ℂ) :=
  contraction α s (Doublet.fuse (coefficients M s) label (Doublet.order p s) z)

/-- The unitary part of a trial. -/
def polished (M : ℕ → Block (Mat α)) (p s : ℕ) : ℂ → PairM (SymIdx 2 s) α :=
  Doublet.polished (contraction α s) (coefficients M s) label p

def error (p s : ℕ) (D : ℝ) :=
  2 * Real.exp (4*D) * (Real.exp (4*D)^2 + 1) / (s:ℝ)^p

structure Approximation (M : ℕ → Block (Mat α)) (p s : ℕ) (D : ℝ)
    (U : ℂ → PairM (SymIdx 2 s) α) : Prop where
  controlled : Doublet.Controlled (coefficients M s) label (Doublet.order p s) D (Real.sqrt s)
  differentiable : DifferentiableOn ℂ U (Metric.ball 0 (1/2))
  unit : ∀ x : ℝ, |x| ≤ 1/2 → star (U x) * U x = 1 ∧ U x * star (U x) = 1
  close : ∀ z : ℂ, ‖z‖ ≤ 1/2 → ‖U z - trial M p s z‖ ≤ error p s D
  formal : Jet (Doublet.order p s) U (formal M s)
  symmetries : ∀ z : ℂ, ‖z‖ ≤ 1/2 → ∀ T, Commute T (trial M p s z) →
    Commute T (star (trial M p s (star z))) → Commute T (U z)
  small : ∀ z : ℂ, ‖z‖ ≤ 1/2 →
    ‖Polar.delta (Doublet.reflected (trial M p s) z)‖ ≤ 1/2

variable [Nonempty α]

theorem approximate (hm : Solution q j M) (hc : Compact q j)
    (h : Doublet.Controlled (coefficients M s) label (Doublet.order p s) D (Real.sqrt s))
    (hs : 2 * (Real.exp (4*D)^2 + 1) ≤ (s:ℝ)^p) :
    Approximation M p s D (polished M p s) := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := Jet.normalized_fusion (κ:=contraction α s) h
    contraction_le (corner α s).one (unitary_series hm hc h.size) hs
  exact ⟨h,h₁,h₂,h₃,h₄,h₅,h₆⟩

variable {ι : Type} {F : Cartesian.Family ι (Mat α)} {m n : ℕ} {t : Finset ι}

theorem intervals (hc : F.Hermitian) (hmn : m ≤ n)
    (hs : ∀ i ∈ t, m ≤ F.lo i ∧ F.hi i ≤ n) (ht : ∀ c, F.test m n t c) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ p : ℕ, 0 < p → ∀ᶠ s : ℕ in atTop,
    ∀ c : ι → ℝ, (∀ i ∈ t, |c i| ≤ Real.sqrt s) →
    ∃ U, Approximation (F.encoded.passage m n t (fun i => c i)) p s D U := by
  obtain ⟨D,hD,hb⟩ := Cartesian.Family.passage_bound hc hmn hs ht
  refine ⟨D,hD,fun p hp => ?_⟩
  have hl : Tendsto (fun n : ℕ => (n:ℝ)^p) atTop atTop :=
    (tendsto_pow_atTop hp.ne').comp tendsto_natCast_atTop_atTop
  filter_upwards [Doublet.eventually_controlled p hD,eventually_ge_atTop 1,
      hl.eventually (eventually_ge_atTop (2*(Real.exp (4*D)^2 + 1)))] with s h he hh
  intro c hcost
  let b := fun i => (c i:ℂ)
  have H := Cartesian.Family.passage_solution hc hmn hs ht b
  have hr : 1 ≤ Real.sqrt s := Real.one_le_sqrt.mpr (by exact_mod_cast he)
  have Hc : Compact (total F.encoded.site m n) (F.encoded.parameter m n t b) := by
    have heq : F.encoded.parameter m n t b = -(F.encoded.vary c).charge m n t := by
      simp only [b,Chain.parameter,Complex.coe_smul]
      rfl
    rw [heq]
    exact (hc.compact c).charge m n t
  have Hbound := hb b (Real.sqrt s) hr
    (fun i hi => by simpa [b,Real.norm_eq_abs] using hcost i hi)
  exact ⟨_,approximate H Hc (h _ _ hr le_rfl bounded_labels (coefficients_initial H)
    (fun i n => (coefficients_bound _ i n).trans (Hbound n))) hh⟩

theorem finite_intervals {r : ℕ} (hc : F.Hermitian) (hmn : m ≤ n)
    (hs : ∀ i ∈ t, m ≤ F.lo i ∧ F.hi i ≤ n)
    (hw : ∀ i ∈ t, F.hi i - F.lo i ≤ r)
    (ht : ∀ a b, m ≤ a → a ≤ b → b ≤ n → b-a ≤ 3*(r-1)+1 →
      ∀ v ⊆ t, (∀ i ∈ v, a ≤ F.lo i ∧ F.hi i ≤ b) → v.card ≤ 3 →
      (∀ k, a < k → k < b → ∃ i ∈ v, F.lo i < k ∧ k < F.hi i) →
      ∀ c : ι → ℝ, (∀ i ∈ v, Sample (c i)) → F.test a b v c) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ p : ℕ, 0 < p → ∀ᶠ s : ℕ in atTop,
    ∀ c : ι → ℝ, (∀ i ∈ t, |c i| ≤ Real.sqrt s) →
    ∃ U, Approximation (F.encoded.passage m n t (fun i => c i)) p s D U :=
  intervals hc hmn hs (F.finite_test hmn hs hw ht)

end Kpz.Yangian.Corrected.Symmetric
