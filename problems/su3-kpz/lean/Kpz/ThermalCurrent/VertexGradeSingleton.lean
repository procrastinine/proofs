import Kpz.ThermalVertex.Single
import Kpz.ThermalVertex.Current
import Kpz.ThermalCurrent.SpinInput

/-!
# A singleton loss at every rapidity

Conservation gives the same transferred spin variance on the site
and the register. Once the latter has at least twice the variance
of the site, the return amplitude on the register is nonnegative
and the site estimate bounds the loss of squared amplitude.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.ThermalState
open Kpz.LaxFamily Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.Yangian
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.ThermalCurrent

variable {α : Type} [Fintype α] [DecidableEq α]
    {N d n : ℕ} {G : LieAlg N} {A : Rep G α} {V : Rep G (Fin d)}

open Kpz.ThermalVertex

variable [NeZero d] [Nonempty α] {R : Gate α d}
    {η : Bond d} {u β M : ℝ} {v : Fin N → ℝ}

theorem spin_singleton (hV : SingleSpin V) (hv : 0 < V.cT)
    (h : GateAt A V u R.R) (hm : ‖pairX A V‖ ≤ M)
    (hA : 2 * V.cT ≤ A.cT) (B : SpinInput η V v A R) (β : ℝ) :
    G.Cadj * V.cT ≤ 2 * (u^2 + M^2) * (1 - ‖through η β R (A.act v) 0‖^2) := by
  obtain ⟨b,_⟩ := Function.ne_iff.mp B.dir
  obtain ⟨a,ha⟩ := exists_mode B.rot hV hv b
  have haux := ha.aux B.rot (singleSpin_of_sectors B.sec B.coef.ne') B.coef b v
  have he : R.ChargeGate (A.act v) (V.act v) ((1-a*V.cT/A.cT:ℝ):ℂ) :=
    ⟨rotates_act B.rot v,haux⟩
  have hr := ms_nonneg (siteR V b + R.Rᴴ * siteR V b * R.R)
  rw [ms_return R.unit_left,site_ms,ha.change] at hr
  have hn := ms_nonneg (adM (siteR V b) R.R)
  rw [ha.change] at hn
  have ht : a*V.cT/A.cT ≤ 1 := (div_le_one B.coef).mpr (le_trans (by linarith only [hr]) hA)
  have hc : 0 ≤ a*V.cT/A.cT := div_nonneg (by linarith only [hn]) B.coef.le
  rw [through,transmission_single η β he B.nonzero,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  refine le_trans (b:=2 * (u^2+M^2) * (a*V.cT/A.cT)) ?_ (mul_le_mul_of_nonneg_left
    (by nlinarith only [mul_nonneg hc (sub_nonneg.mpr ht)]) (by positivity))
  rw [← mul_div_assoc,le_div_iff₀ B.coef]
  linarith only [mul_le_mul_of_nonneg_right (ha.bounds hv h b hm).2 hv.le]

end Kpz.ThermalCurrent
