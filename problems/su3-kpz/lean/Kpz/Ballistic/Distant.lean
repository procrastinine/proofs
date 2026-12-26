import Kpz.Ballistic.Endpoint

/-!
# A uniform estimate at either boundary

For a separation of at least three times the truncation radius, the
relative weight and the free connected correlation both have
exponentially small errors. The estimate allows an arbitrary physical
observable on the far side.
-/

noncomputable section

open Matrix Finset Filter Kpz.Lax Kpz.LaxFamily Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.ThermalState
open Kpz.ThermalState.Block Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.ThermalCurrent
open scoped Matrix.Norms.L2Operator Topology InnerProductSpace ComplexConjugate Kronecker

namespace Kpz.Ballistic

variable {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] {d m n : ℕ} [NeZero d]
variable {b : Bool} {r : ℕ} {A : Obs d (n+1)}

def Far (b : Bool) (r : ℕ) (A : Obs d (n+1)) : Prop :=
  if b then Before (n-(3*r+1)) A else After (3*r+2) A

omit [NeZero d] in
lemma Far.away (h : Far b r A) : (siteMU (endSite b n)).Comm A := by
  cases b
  · exact (show After (3*r+2) A from h) _ (by simp [endSite])
  · exact (show Before (n-(3*r+1)) A from h) _ (by simp [endSite])

variable (η : Bond d) (β : ℝ) (L : Buffer (correctionBound η (β/2)))

lemma distant_free (ha : Far b r A) (hr : 3*r+2 ≤ n) (W : Obs d (n+1))
    (hw : ∀ j, r < (offset (endSite b n) j).natAbs → (siteMU j).Comm W) :
    ‖connected (η.HZ 0 (n+1)) β W A‖ ≤ L.coeff * L.q⁻¹^r * ‖W‖ * ‖A‖ := by
  have hq := L.qpos
  rw [HZ_all,inv_pow,← div_eq_mul_inv,div_mul_eq_mul_div,div_mul_eq_mul_div,
    le_div_iff₀ (by positivity)]
  cases b
  · have hW : Before (r+1) W := by
      intro i hi
      apply hw
      simp [offset,endSite]
      omega
    exact finite_decay η univ L le_rfl hW (show After (3*r+2) A from ha)
      (by omega) (Or.inr (by omega))
  · have hW : After (n-r) W := by
      intro i hi
      apply hw
      simp only [offset,endSite,ite_true,Fin.val_last]
      omega
    have hA : Before (n-(3*r+1)) A := ha
    rw [connected_swap _ _ (commute_separate hA (hW.weaken (by omega))).symm,
      mul_right_comm L.coeff]
    exact finite_decay η univ L le_rfl hA hW (by omega) (Or.inr (by omega))

def endConstant (B : ℝ) := 8 * price η (-β) B ^ 2 * (1+L.coeff)

lemma endConstant_pos (B : ℝ) : 0 < endConstant η β L B := by
  have := L.coeff_pos
  have := price_pos η (-β) B
  unfold endConstant
  positivity

lemma distant_end {B : ℝ} {E X : Joint α d (n+1)}
    (hx : Perturbation (endSite b n) X B) (he : OnSite (endSite b n) E)
    (ha : Far b r A) (hr : 3*r+2 ≤ n) :
    ‖connected (free η α n + X) β (siteHom α _ A) E‖ ≤
      endConstant η β L B * L.q⁻¹^r * ‖E‖ * ‖A‖ := by
  have hq := L.qpos
  have hc := L.coeff_pos
  have hh : (1/2:ℝ) ≤ L.q⁻¹ := by
    rw [← one_div]
    exact one_div_le_one_div_of_le hq (by linarith [L.small_rate])
  have hs : connected (free η α n + X) β (siteHom α _ A) E =
      connected (free η α n + X) β E (siteHom α _ A) := by
    rw [connected,connected,(he _ ha.away).eq,mul_comm]
  rw [hs]
  refine (end_insert η β hx he (by omega : r ≤ n) A (by positivity : 0 ≤ L.coeff * L.q⁻¹^r)
    (distant_free η β L ha hr)).trans ?_
  rw [endConstant,mul_assoc _ (1 + L.coeff),add_mul,one_mul]
  gcongr

end Kpz.Ballistic
