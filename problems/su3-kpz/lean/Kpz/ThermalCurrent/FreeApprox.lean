import Kpz.ThermalTransport.ProjectionWave
import Kpz.ThermalCurrent.LaxCut

/-!
# Convergence of a translated cutting operation in free Gibbs boxes

At fixed displacement the local approximation uses the same
single-site seed as the approximation at the origin. Only the
number of spins to the left of the seed changes.
-/

noncomputable section

open Matrix Filter Topology Kpz.Lax Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.ThermalState
open Kpz.LaxFamily Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.Yangian
open scoped Matrix.Norms.L2Operator InnerProductSpace ComplexConjugate

namespace Kpz.ThermalCurrent

variable {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]
    {d : ℕ} [NeZero d] {η : Bond d} {β : ℝ} {G : GibbsLimit η β} {R : Gate α d}

variable (R : Gate α d) (Q : Matrix α α ℂ)

/-- Charge in the register after the first k sites of an r-site interval. -/
def prefixRegister (r k : ℕ) : Joint α d r :=
  (R.Uk k)ᴴ * auxHom α _ Q * R.Uk k

/-- Shift a cut by a signed number of sites before closing the interval. -/
def boxRegister (a : ℤ) (t : ℕ) :=
  prefixRegister R Q (edges t+1) (((t:ℤ)+1+1+a).toNat)

theorem shifted_projection (a : ℤ) (t k : ℕ) (hk : (k:ℤ) ≤ (t:ℤ)+1+a) :
    siteBox α t (translate a (finiteRegister R Q k)) =
      siteHom α _ (ptrA (stage R (chargeSeed R Q) (edges t) ((t:ℤ)+1+a).toNat k)) := by
  rw [siteBox, ← show -a+a = 0 by ring, inBox_translate, ← projection_register]
  rw [stage, ptrA_pad, ← Bond.padL_shift 0 (-a-((t:ℤ)+1)), zero_add, padL_apply,
    show -a-((t:ℤ)+1) + (((((t:ℤ)+1+a).toNat-k):ℕ):ℤ) = -(↑(k+0):ℤ) by omega]
  rfl

variable {R}

theorem translated_register (hf : Fresh η β R) (a : ℤ) :
    LocalApproximation η β (boxRegister R Q a) (fun k => translate a (finiteRegister R Q k)) := by
  intro ε hε
  have ht := (hf.tail_limit (chargeSeed R Q)).pow 2
  rw [zero_pow (by norm_num : 2 ≠ 0)] at ht
  filter_upwards [ht.eventually (gt_mem_nhds hε)] with k hk
  filter_upwards [eventually_ge_atTop (k+a.natAbs)] with t htk
  have hN : ((t:ℤ)+1+a).toNat + 1 ≤ edges t + 1 := by unfold edges; omega
  have hk' : k ≤ ((t:ℤ)+1+a).toNat := by omega
  have he : boxRegister R Q a t =
      extendLeft R (edges t+1) ((t:ℤ)+1+a).toNat (chargeSeed R Q) := by
    rw [boxRegister, prefixRegister, extend_register R Q hN,
      show ((t:ℤ)+1+1+a).toNat = ((t:ℤ)+1+a).toNat+1 by omega]
  rw [← thermal_sq, he, shifted_projection R Q a t k (by omega)]
  exact (pow_le_pow_left₀ (thermal_nonneg _ _ _)
    (hf.stage_approximation (chargeSeed R Q) hN hk') _).trans (le_of_lt hk)

end Kpz.ThermalCurrent
