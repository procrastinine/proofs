import Kpz.YangianCorrected.JetFusion
import Kpz.YangianCorrected.Interchange

/-!
# Exact formal interchange implies a polynomially small defect

The formal and analytic interchange matrices use the same adjacent
ratios. Substituting their jets in the dynamical identity now needs
only a product calculation in the formal matrix algebra.
-/

noncomputable section
namespace Kpz.Yangian.Corrected
open Asymptotics Topology Filter Finset
variable {A B : Type*} [NormedRing A] [NormedAlgebra ℂ A]
  [NormedRing B] [NormedAlgebra ℂ B]

namespace Jet
open PowerSeries Doublet
variable {m t p : ℕ} {d : ℝ}

def rationalStep (d : ℝ) (v : ℂ) (j : ℕ) : PowerSeries ℂ :=
  let w := X * C (v * Complex.I * (totalSpin d (j+1) : ℂ))
  (C (d:ℂ) + w) * (C (d:ℂ) - w)⁻¹

def eigenvalue (d : ℝ) (v : ℂ) (i : ℕ) := ∏ j ∈ range i, rationalStep d v j

def exchangeSeries (P : Fin (t+1) → A) (d : ℝ) (v : ℂ) :=
  ∑ i : Fin (t+1), times (eigenvalue d v i) (P i)

theorem jet_step (hd : 0 < d) (v : ℂ) (j m : ℕ) :
    Jet m (fun z => step d (v*z) j) (rationalStep d v j) := by
  have hx := (variable_jet m).mul (const (v * Complex.I * (totalSpin d (j+1) : ℂ)))
  have he : (fun z => z * (v * Complex.I * (totalSpin d (j+1) : ℂ))) =
      fun z => shift d (v*z) j := by ext z; unfold shift; ring
  rw [he] at hx
  have hi := ((const (d:ℂ)).sub hx).scalar_inverse (by simp [shift,hd.ne']) (by simp [hd.ne'])
  simpa only [step,rationalStep,div_eq_mul_inv] using ((const (d:ℂ)).add hx).mul hi

theorem jet_eigenvalue (hd : 0 < d) (v : ℂ) (i m : ℕ) :
    Jet m (fun z => phase d (v*z) i) (eigenvalue d v i) := by
  induction i with
  | zero => simpa [phase,eigenvalue] using Jet.one (A:=ℂ) (m:=m)
  | succ n ih =>
    simp only [phase,eigenvalue,prod_range_succ]
    exact ih.mul (jet_step hd v n m)

theorem jet_intertwiner (hd : 0 < d) (P : Fin (t+1) → A) (v : ℂ) (m : ℕ) :
    Jet m (fun z => intertwiner P d (v*z)) (exchangeSeries P d v) :=
  Jet.sum (f:=fun i : Fin (t+1) => fun z => phase d (v*z) i • P i)
    (P:=fun i : Fin (t+1) => times (eigenvalue d v i) (P i)) univ
    (fun i _ => (jet_eigenvalue hd v i m).times_const (P i))

theorem interchange {I : Type*} [Fintype I] (hd : 0 < d) (ht : (t:ℝ) ≤ d) (ht₀ : 1 ≤ t)
    {T Q : I → A} (hT : ∀ i, ‖T i‖ ≤ 2*d) {P : Fin (t+1) → A}
    (hr : ∀ i, casimir T * P i = (totalCas d i : ℂ) • P i)
    (hl : ∀ i, P i * casimir T = (totalCas d i : ℂ) • P i)
    (hp : ∀ i j, Commute (T j + Q j) (P i))
    (hn : ∀ i, ‖P i‖ ≤ 1)
    {X Y : ℂ → A} (hx : DifferentiableOn ℂ X (Metric.ball 0 (1/4)))
    (hy : DifferentiableOn ℂ Y (Metric.ball 0 (1/4)))
    (hi : ∀ z : ℂ, ‖z‖ < 1/4 → ∀ j, Commute (T j + Q j) (X z))
    {K : ℝ} (hk : 0 ≤ K)
    (hu : ∀ z : ℂ, ‖z‖ < 1/4 → ‖X z‖ ≤ K ∧ ‖Y z‖ ≤ K)
    {M N : PowerSeries A} (hj : Jet (order (p+2) t) X M) (hj' : Jet (order (p+2) t) Y N)
    (he : exchangeSeries P d 1 * M * exchangeSeries P d (-1) = N)
    {a : ℂ} (ha : ‖a‖ ≤ 1/8) :
    ‖defect P d X Y a‖ ≤ (4 * Real.exp (4 * ∑ j, ‖Q j‖) + 1) * K / (t:ℝ)^p := by
  have hv := ((jet_intertwiner hd P 1 _).mul hj).mul (jet_intertwiner hd P (-1) _)
  simp only [one_mul,neg_one_mul,he] at hv
  exact interchange_estimate hd ht ht₀ hT hr hl hp hn hx hy hi hk hu
    (sub_eq_zero.mpr (hv.initial.trans hj'.initial.symm)) (hv.cancel hj') ha

end Jet
end Kpz.Yangian.Corrected
