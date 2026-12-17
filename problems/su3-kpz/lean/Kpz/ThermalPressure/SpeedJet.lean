import Kpz.ThermalPressure.PhysicalEnd
import Kpz.ThermalPressure.GreenTilt

/-!
# A common formula for the three physical velocity coefficients
-/

noncomputable section

open Matrix Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.ThermalDefect
open Kpz.ThermalState Kpz.Rows.Finite Filter Metric
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder Topology

namespace Kpz.ThermalPressure

open Kpz.Yangian.Thermodynamic
variable {d n : ℕ} [NeZero d] {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]


open Kpz.Yangian.Cells Kpz.Yangian.Periodic Kpz.Yangian.Cells.Displacement
open Kpz.Profile Kpz.Profile.Cut Kpz.ThermalState.Fusion
open Kpz.ThermalHierarchy Kpz.Profile.Cut.Jet
variable {N m : ℕ} [NeZero m] {G : LieAlg N} {V : LaxFamily.Rep G (Fin d)}
    {Q : RationalSquare V} {c : Flows} {U : ℂ → Term α d} {w : ℂ}
variable {k : ℕ} {i : RowIndex k} {L : Line Q m} {D : ℝ}

variable {site : RowIndex k} {atoms : AtomTable} {edge : ℕ → ℂ → ℂ}
    {rows : RowIndex k → SpectralRow Q} {b : ℂ} {A : ∀ i, Rep G (rows i).Aux}
    {r C t : ℝ}


def speedJet (site : RowIndex k) (L : Line Q m) (b : ℂ) (t : ℝ) : Fin 3 → ℝ :=
  ![speed site L b t,deriv (speed site L b) t,deriv (deriv (speed site L b)) t]

lemma ratio_cast (k p q : ℕ) : ((ratio k p q).re : ℂ) = ratio k p q := by
  have he : ratio k p q = (((p:ℝ)*((k:ℝ)-p)*(q*(q+k)) / (k^2-1):ℝ):ℂ) := by
    unfold Fusion.ratio Fusion.area
    push_cast
    rfl
  rw [he,Complex.ofReal_re]

lemma speedJet_eq (h : ExpansionAlong (ratios L rows) (endEnergy L b) t)
    (hr : Fusion.Regular (ratios L rows)) (site : RowIndex k) (j : Fin 3) :
    (speedJet site L b t j : ℂ) =
      ratio k (site.1.val+1) (site.2+1) * (affineJet L.a L.b t j 0 : ℂ) -
        2/k*series (endEnergy L b) t j := by
  have he (F : ℂ) (hf : F.im = 0) : (F.re : ℂ) = F := Complex.ext rfl hf.symm
  obtain ⟨h₀,h₁,h₂⟩ := h.real hr site
  fin_cases j
  · change (speed site L b t : ℂ) = _ * (L.interaction t 0:ℂ) - _ * endEnergy L b t
    rw [speed,endValue,Complex.ofReal_sub,Complex.ofReal_mul,ratio_cast,
      Complex.ofReal_mul,he _ h₀]
    push_cast
    rfl
  · change ((deriv (speed site L b) t : ℝ) : ℂ) = _ * (L.b 0:ℂ) - _ * deriv (endEnergy L b) t
    rw [speed_first,Complex.ofReal_sub,Complex.ofReal_mul,ratio_cast,Complex.ofReal_mul,he _ h₁]
    push_cast
    rfl
  · change ((deriv (deriv (speed site L b)) t : ℝ) : ℂ) =
      _ * ((0:ℝ):ℂ) - _ * deriv (deriv (endEnergy L b)) t
    rw [speed_second,Complex.ofReal_mul,he _ h₂,Complex.ofReal_zero,mul_zero,zero_sub]
    push_cast
    rw [neg_mul]

variable {u : ℕ} (h : ∀ i, Chart (rows i) (A i) i u)
    (ht : ∀ i j l, ntr ((A i).T j * (A i).T l) = if j=l then (variance i:ℂ)*b else 0)
    (hm : SourceModel site atoms edge) (hl : SiteLaw rows (siteSource site atoms edge))

include h ht hm hl

theorem chart_green (L : Line Q m) (t : ℝ) (j : Fin 3) :
    GreenExpansion
      (tiltJet (ratios L rows) (siteSource site atoms edge) L.a L.b t j)
      (speedJet site L b t j : ℂ) := by
  rw [speedJet_eq ((chart_bound h m).asymptotic ht hl L t) (hl.regular L)]
  exact (chart_width h ht hm hl L t j).green hm _

theorem chart_probability (L : Line Q m) (t : ℝ) :
    ProbabilityBound (mixedWeight
      (tiltJet (ratios L rows) (siteSource site atoms edge) L.a L.b t 0)) :=
  probability_bound (((chart_bound h m).asymptotic ht hl L t).odds
      (hm.small (L.a + t • L.b))).tail
    (tiltJet_probability (hl.regular L) hm L.a L.b t)


end Kpz.ThermalPressure
