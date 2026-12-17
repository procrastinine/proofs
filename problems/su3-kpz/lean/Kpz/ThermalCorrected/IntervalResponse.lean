import Kpz.ThermalCorrected.SpinResponse
import Kpz.YangianCorrected.PhysicalSymbol
import Kpz.YangianCorrected.RegisterGrowth

/-!
# Measured coefficients of the actual symmetric-register response

The projections of the second-order term are respectively the
physical spin variance and the total physical spin. The third-order
register trace detects precisely the corrected physical charge.
-/

noncomputable section
namespace Kpz.ThermalTransport.FiniteRow.SpinMoment

open Kpz.Yangian Kpz.Yangian.Corrected Kpz.Yangian.Corrected.Symmetric
open Kpz.Lax Kpz.LaxFamily Kpz.ThermalCurrent Matrix Complex PowerSeries
open scoped Kronecker Matrix.Norms.L2Operator

variable {ι α : Type} [Fintype α] [DecidableEq α]
    {F : Cartesian.Family ι (Mat α)} {t : Finset ι} {r m n s p L : ℕ}

theorem register_variance (s : ℕ) :
    variance (ntrL (SymIdx 2 s)) (spin s) = s*(s+2:ℂ)/12 := by
  have he := congrArg (ntrL (SymIdx 2 s)) (Symmetric.casimir s)
  have hi := trace_invariant (Symmetric.vector s)
  simp only [map_sum,hi.second,ite_true,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,map_smul,smul_eq_mul,ntrL_apply,ntr_one,mul_one] at he
  push_cast at he
  linear_combination (1/3:ℂ) * he

def field (F : Cartesian.Family ι (Mat α)) (t : Finset ι) (m n s : ℕ) :=
  let U := formal (F.stepSeries t m n (fun _ => 1)) s
  Jet.reflected U * PowerSeries.C (axis (spin s) α) * U

theorem field_carries (h : F.Tested t r) (hm : m ≤ n) (hs : 0 < s) :
    Conjugation.Carries (formal (F.stepSeries t m n (fun _ => 1)) s)
      (field F t m n s) (axis (spin s) α) := by
  let U := formal (F.stepSeries t m n (fun _ => 1)) s
  have hb : coeff 0 U = 1 := (h.symbols hm hs).1
  have hu : IsUnit U := PowerSeries.isUnit_iff_constantCoeff.mpr
    (by rw [← coeff_zero_eq_constantCoeff_apply,hb]; exact isUnit_one)
  have hh : Jet.reflected U * U = 1 :=
    unitary_series (h.solution hm _) (h.compact m n) hs
  have hr : U * Jet.reflected U = 1 := by
    apply hu.mul_right_cancel
    rw [mul_assoc,hh,mul_one,one_mul]
  refine ⟨hb,?_⟩
  change U * (Jet.reflected U * C _ * U) = _
  rw [← mul_assoc,← mul_assoc,hr,one_mul]

theorem field_jet {D : ℝ} {U : ℂ → PairM (SymIdx 2 s) α}
    (ha : Approximation (F.stepSeries t m n (fun _ => 1)) p s D U) :
    Jet (Doublet.order p s) (fun z => star (U (star z)) * axis (spin s) α * U z)
      (field F t m n s) := (ha.formal.star_flip.mul (Jet.const _)).mul ha.formal

theorem trace_coefficients {Q Z : Cartesian (Mat α)}
    {M X : PowerSeries (PairM (SymIdx 2 s) α)}
    (hc : Conjugation.Carries M X (axis (spin s) α))
    (hv : Cartesian.Vector Q Q) (hz : Cartesian.Vector Q Z)
    (h₁ : coeff 1 M = (2*I/s) • spinBond (spin s) Q)
    (h₂ : Conjugation.secondLog M = (4*I/(s:ℂ)^2) • spinBond (spin s) Z)
    {P : Mat α} (hp : ∀ i, Commute P (Q i)) :
    let V := variance (state P) Q
    let v : ℂ := s*(s+2:ℂ)/12
    contract P (coeff 1 X) = 0 ∧ trL (coeff 1 X) = 0 ∧
    contract P (coeff 2 X) = (-4*V/(s:ℂ)^2) • spin s 2 ∧
    trL (coeff 2 X) = (4*v/(s:ℂ)^2) • Q 2 ∧
    trL (coeff 3 X) = (8*v/(s:ℂ)^3) • Z 2 := by
  have hq := state_invariant hv hp
  have ht := trace_invariant (Symmetric.vector s)
  refine ⟨physical_linear hc hq h₁,trace_linear hc,?_,?_,?_⟩
  · rw [physical_quadratic hc ht.spin hq hz h₁ h₂]
    congr 1
    rw [div_pow,mul_pow,I_sq]
    ring
  · rw [trace_quadratic hc ht hv h₁,register_variance]
    congr 1
    rw [div_pow,mul_pow,I_sq]
    ring
  · rw [trace_cubic hc ht hv hz h₁ h₂,register_variance]
    congr 1
    rw [div_mul_div_comm,show 2*I*(4*I) = -8 by linear_combination 8 * I_mul_I]
    ring

theorem coefficients (h : F.Tested t r) (hm : m ≤ n) (hs : 0 < s)
    {P : Mat α} (hp : ∀ i, Commute P (Cartesian.Q F.S m n i)) :
    let X := field F t m n s
    let Q := Cartesian.Q F.S m n
    let V := variance (state P) Q
    let v : ℂ := s*(s+2:ℂ)/12
    contract P (coeff 1 X) = 0 ∧ trL (coeff 1 X) = 0 ∧
    contract P (coeff 2 X) = (-4*V/(s:ℂ)^2) • spin s 2 ∧
    trL (coeff 2 X) = (4*v/(s:ℂ)^2) • Q 2 ∧
    trL (coeff 3 X) = (8*v/(s:ℂ)^3) • F.corrected t m n 2 := by
  obtain ⟨_,h₁,h₂⟩ := h.symbols hm hs
  have hc := field_carries h hm hs
  have hv := F.total_cartesian hm
  have hz := F.corrected_vector t hm
  exact trace_coefficients hc hv hz h₁ h₂ hp

end Kpz.ThermalTransport.FiniteRow.SpinMoment

