import Kpz.YangianEnergy.SmallFields

/-!
# The lower bound along rings of whole cells

For the concrete hierarchy, the needed small-field bounds follow
from one-dimensional finite-temperature clustering. It remains to
compare drift derivatives and current correlations with their
thermodynamic limits.
-/

noncomputable section

open Matrix Filter Topology Kpz.LaxFamily Kpz.ThermalHierarchy Kpz.ThermalTransport

namespace Kpz.Yangian.RationalSquare

open Periodic

variable {d m N : ℕ} [NeZero d] [NeZero m] {G : LieAlg N} {V : Rep G (Fin d)}
    (Q : RationalSquare V) {c : Flows}

/-- n cells each containing m sites. At n=0 a one-cell value is used
to extend the sequence to all natural numbers. -/
def countedRing (hc : width c + 1 ≤ m) (β : ℝ) (v : Fin N → ℝ) (n : ℕ) :
    ThermalHierarchy.Ring :=
  if hn : n = 0 then Q.flowRing (fit (L := 1) hc) β v
  else
    letI : NeZero n := ⟨hn⟩
    Q.flowRing (fit (L := n) hc) β v

theorem countedRing_eq (hc : width c + 1 ≤ m) (β : ℝ) (v : Fin N → ℝ) (n : ℕ) [NeZero n] :
    Q.countedRing hc β v n = Q.flowRing (fit (L := n) hc) β v := by
  rw [countedRing, dite_eq_right (NeZero.ne n)]

theorem counted_variance (hc : width c + 1 ≤ m) (β : ℝ) (v : Fin N → ℝ) :
    ∃ B : ℝ, ∀ᶠ n : ℕ in atTop, (Q.countedRing hc β v n).SmallFields β (m*n : ℕ) B := by
  obtain ⟨B, _, he⟩ := Q.smallFields hc v |β|
  refine ⟨B, ?_⟩
  filter_upwards [eventually_ge_atTop 4] with n hn
  let _ : NeZero n := ⟨by omega⟩
  rw [Q.countedRing_eq]
  exact he hn le_rfl

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {E : Equilibrium F} (A : Charge E)
    {β r a : ℝ} {ε : ℕ → ℝ} {M χ : Flows → ℝ} {C : ℝ}
    {u : Flows →ₗ[ℝ] (Flows → ℝ)}

theorem flow_lower (hc : width c + 1 ≤ m) (v : Fin N → ℝ)
    (hr : 0 < r) (ha : 0 < -a)
    (hlim : Tendsto (fun n => deriv ((Q.countedRing hc β v n).drift β (m*n : ℕ)) 0)
      atTop (𝓝 a))
    (herr : Tendsto (fun n : ℕ => ((m*n:ℕ):ℝ)*ε n) atTop (𝓝 0))
    (hcomp : ∀ᶠ n : ℕ in atTop, ∀ s, 0 ≤ s → r*s ≤ (m*n : ℕ) →
      (Q.countedRing hc β v n).autocorrelation β (m*n : ℕ) s ≤ (E.phi A.j A.j 0 s).re + ε n) :
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ t in atTop, b*t ≤ A.correlation.moment 2 t := by
  obtain ⟨B, hb⟩ := Q.counted_variance hc β v
  exact linear_lower_multiple A (Q.countedRing hc β v) m hr ha hlim hb herr hcomp

theorem static_lower (hc : width c + 1 ≤ m) (v : Fin N → ℝ)
    (D : Drift χ u) (S : Static M χ C) (R : Regular M)
    (hc' : c ≠ 0) (hr : 0 < r)
    (hlim : Tendsto (fun n => deriv ((Q.countedRing hc β v n).drift β (m*n : ℕ)) 0)
      atTop (𝓝 (deriv (fun t : ℝ => u c (β • c + t • shift c)) 0)))
    (herr : Tendsto (fun n : ℕ => ((m*n:ℕ):ℝ)*ε n) atTop (𝓝 0))
    (hcomp : ∀ᶠ n : ℕ in atTop, ∀ s, 0 ≤ s → r*s ≤ (m*n : ℕ) →
      (Q.countedRing hc β v n).autocorrelation β (m*n : ℕ) s ≤ (E.phi A.j A.j 0 s).re + ε n) :
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ t in atTop, b*t ≤ A.correlation.moment 2 t :=
  Q.flow_lower A hc v hr (D.slope S R hc' β) hlim herr hcomp

end Kpz.Yangian.RationalSquare
