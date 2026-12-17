import Kpz.YangianEnergy.DriftLimit

/-!
# A lower bound from the slope of the thermodynamic drift

Once the thermodynamic current drift has a negative slope, the only
comparison with rings still needed is for the current autocorrelation
inside the propagation cone. The static quantity is evaluated at
infinite volume.
-/

noncomputable section

open Matrix Filter Topology Kpz.LaxFamily Kpz.ThermalHierarchy Kpz.ThermalTransport

namespace Kpz.Yangian.RationalSquare

open Periodic

variable {d m N : ℕ} [NeZero d] [NeZero m] {G : LieAlg N} {V : Rep G (Fin d)}
    (Q : RationalSquare V) {c : Flows}
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {E : Equilibrium F} (A : Charge E)
    {β r : ℝ} {ε : ℕ → ℝ} {M χ : Flows → ℝ} {C : ℝ}
    {u : Flows →ₗ[ℝ] (Flows → ℝ)}
    (hc : width c + 1 ≤ m) (v : Fin N → ℝ)
    (hr : 0 < r)
    (herr : Tendsto (fun n : ℕ => ((m*n:ℕ):ℝ)*ε n) atTop (𝓝 0))
    (hcomp : ∀ᶠ n : ℕ in atTop, ∀ s, 0 ≤ s → r*s ≤ (m*n : ℕ) →
      (Q.countedRing hc β v n).autocorrelation β (m*n : ℕ) s ≤ (E.phi A.j A.j 0 s).re + ε n)

include hr herr hcomp

theorem thermodynamic_lower (ha : 0 < -deriv (Q.thermodynamicDrift hc β v) 0) :
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ t in atTop, b*t ≤ A.correlation.moment 2 t :=
  Q.flow_lower A hc v hr ha (Q.drift_derivative_limit hc β v (by norm_num)) herr hcomp

theorem static_lower_of_values (D : Drift χ u) (S : Static M χ C) (R : Regular M)
    (hc' : c ≠ 0)
    (hu : ∀ᶠ s : ℝ in 𝓝 0, Tendsto (fun n => (Q.countedRing hc β v n).drift β (m*n : ℕ) s)
      atTop (𝓝 (u c (β • c + s • shift c)))) :
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ t in atTop, b*t ≤ A.correlation.moment 2 t :=
  Q.static_lower A hc v D S R hc' hr (Q.drift_derivative_of_values hc β v hu) herr hcomp

end Kpz.Yangian.RationalSquare
