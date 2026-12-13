module

public import Quench.Three.Fusion.Tail
public import Quench.Three.Fusion.EndLog
public import Quench.Potts.FactorNorm

/-!
# Existence of logarithms at the far end

The possible vanishing of W in the charged sector does not require a
nonzero limiting value. Its two numerators are polynomials of finite
order at the origin and its denominator has a nonzero constant term.
-/

@[expose] public section
noncomputable section

open Finset Matrix Filter Topology
namespace Quench.Potts.Three.Spectral

open Complex Contour Inversion

variable {n : ℕ} {β : Bulk ell}

theorem P_endLog (hq : β.Quadratic) : HasEndLog (P β) := by
  obtain ⟨K,hK,h⟩ := hq
  refine ⟨fun t => β.φ (t+1/2),⟨K*4,by positivity,?_⟩,?_⟩
  · filter_upwards [upper_im.eventually (eventually_ge_atTop 1)] with t ht hs
    refine (h _ (central_band hs)).trans ?_
    have hy : 1 ≤ t.im := ht
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hK
    simp [abs_of_nonneg (show 0 ≤ t.im by linarith)]
    nlinarith
  exact Eventually.of_forall fun t ht => ⟨(β.analytic _ (central_band ht)).comp
    (f := fun w => w+1/2) (analyticAt_id.add analyticAt_const),Eventually.of_forall fun _ => rfl⟩

namespace Level

variable (L : Level n)

theorem polynomial_endLog (s : ℂ) : HasEndLog (fun t => L.polynomial s (radial t)) := by
  obtain ⟨m,f,hf,hn,he⟩ := L.polynomial_unit s
  exact HasEndLog.of_order hf hn he

theorem V_endLog (s : ℂ) : HasEndLog (fun t => L.V (t+s)) := by
  refine ((L.polynomial_endLog s).div (HasEndLog.radial_coord.pow n)).congr ?_
  exact Eventually.of_forall fun t => by
    dsimp only
    rw [L.polynomial_at,mul_div_cancel_left₀ _ (pow_ne_zero _ (radial_ne t))]

theorem B_endLog (hq : β.Quadratic) : HasEndLog (L.B β) :=
  (L.V_endLog (1/2)).div ((P_endLog hq).pow n)

theorem w_endLog : HasEndLog (fun t => -L.w t) := by
  have hd : HasEndLog (fun t => radial t ^ 2 + 1) :=
    HasEndLog.of_unit (u := fun x => x^2+1) (analyticAt_id.pow _ |>.add analyticAt_const)
      (by norm_num)
  have h := ((L.polynomial_endLog (1/2)).mul (L.polynomial_endLog (7/2))).div
    (hd.pow (2*n))
  refine ((HasEndLog.const (-parityFactor n) (neg_ne_zero.mpr (parityFactor_ne _))).mul h).congr ?_
  exact Eventually.of_forall fun t => by dsimp only; rw [neg_mul,← L.wModel_at]; rfl

end Level

end Quench.Potts.Three.Spectral
end
