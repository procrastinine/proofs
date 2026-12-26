import Kpz.ThermalPressure.UniformMoment
import Kpz.ThermalTransport.Suppression
import Kpz.ThermalTransport.ExchangeStrength

/-!
# Time to reach the asymptotic width in rectangular exchange

The same limiting profile applies at every fixed inverse temperature.
Its value at zero gives the coefficient of the second moment. Combining
this fact with the sum rule makes it possible to compare the delay at
different temperatures.
-/

noncomputable section

open MeasureTheory Filter Set Kpz.LaxFamily Kpz.Profile Kpz.Profile.Scatter Kpz.ThermalTransport
open Kpz.ThermalHierarchy Kpz.Yangian Kpz.ThermalDefect.Slots.Rectangular
open Kpz.ThermalTransport.SumRule Matrix
open scoped Topology

namespace Kpz.ThermalPressure.Kernel.Onset

variable {n d p m : ℕ} [NeZero d] [NeZero p] [NeZero m] {S : Kpz.LaxFamily.Setting n d}
    (hS : IsDefiningSU S) {site : RowIndex d}
    (D : RectangleModule (Fin p) d (site.1.val+1) (site.2+1))
    (hc : Periodic.width (axis 0) + 1 ≤ m) {v : Fin n → ℝ} (hv : v ≠ 0)
    {q : Matrix (Fin d) (Fin d) ℂ} {Γ : ℝ → ℝ}

abbrev spectrum (b : ℝ) := (siteCharges hS D hc b hv).spectrum.symm

def second (b t : ℝ) := (siteCharges hS D hc b hv).correlation.moment 2 t

def amplitude (Γ : ℝ → ℝ) (b : ℝ) := profileScale hS D b^2 * (2*Γ 0)

def expense (v : Fin n → ℝ) (b : ℝ) :=
  budget (chain hS D) v / (spinVariance d v * spaceFactor hS D b)

def timescale (v : Fin n → ℝ) (Γ : ℝ → ℝ) (b : ℝ) :=
  SumRule.scale |b| (amplitude hS D Γ b) (expense hS D v b)

lemma variance_eq (b t : ℝ) : second hS D hc hv b t = (spectrum hS D hc hv b).variance 0 t :=
  (siteCharges hS D hc b hv).correlation.second_variance (siteCharges hS D hc b hv).transform
    ((siteCharges hS D hc b hv).symm_continuous t)

lemma spin_pos (d : ℕ) [NeZero d] (hv : v ≠ 0) : 0 < spinVariance d v := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hv
  change v i ≠ 0 at hi
  exact div_pos (Finset.sum_pos' (fun _ _ => sq_nonneg _)
    ⟨i,Finset.mem_univ _,sq_pos_of_ne_zero hi⟩) (Nat.cast_pos.mpr (NeZero.pos _))

include hv in
lemma expense_pos (b : ℝ) : 0 < expense hS D v b :=
  div_pos (budget_pos _ _) (mul_pos (spin_pos d hv) (spaceFactor_pos hS D b))

lemma bound (b : ℝ) : Bounded (spectrum hS D hc hv b) |b| (expense hS D v b) := by
  have h := SumRule.exchange_bound (chain hS D) hc (site_act hS D hv) b
  rw [(chain hS D).physical_susceptibility hc v b _,susceptibility_factor hS D hv,smul_axis] at h
  exact h

lemma amplitude_pos (hΓ : 0 < Γ 0) (b : ℝ) : 0 < amplitude hS D Γ b :=
  mul_pos (sq_pos_of_pos (profileScale_pos hS D b)) (by positivity)

section Profile

variable [NeZero (d-1)] (hd : 2 ≤ d) (hΓ : StrongLimit q Γ) (hq : qᴴ = q)
  (hq₀ : q ≠ 0) (hqt : trace q = 0)
include hd hΓ hq hq₀ hqt

theorem asymptotic (b : ℝ) :
    Tendsto (fun t : ℝ => second hS D hc hv b t / t^(4/3:ℝ)) atTop (𝓝 (amplitude hS D Γ b)) := by
  obtain ⟨η,K,hη,hK,h⟩ := uniform_second hS D hd hΓ hq hq₀ hqt hc (flowTime_exchange hS D b) hv
  change ∀ᶠ t : ℝ in atTop, |second hS D hc hv b t/t^(4/3:ℝ) -
    flowScale hS D (Finsupp.single 0 1) b^2*(2*Γ 0)| ≤ K*t^(-η) at h
  simp_rw [flowScale_exchange] at h
  have ht := (tendsto_rpow_neg_atTop hη).const_mul K
  rw [mul_zero] at ht
  exact tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero' (Eventually.of_forall fun _ =>
    dist_nonneg) (by simpa only [Real.dist_eq,amplitude] using h) ht)

theorem finite_delay (b : ℝ) {θ : ℝ} (hθ : θ < 1) :
    (startingTimes (second hS D hc hv b) (amplitude hS D Γ b) θ).Nonempty :=
  SumRule.finite (amplitude_pos hS D (hΓ.zero_pos hd hq hq₀ hqt) b) hθ
    (asymptotic hS D hc hv hd hΓ hq hq₀ hqt b)

end Profile

end Kpz.ThermalPressure.Kernel.Onset
