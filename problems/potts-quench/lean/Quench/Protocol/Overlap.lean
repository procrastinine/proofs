module

public import Quench.Protocol.Contrast

/-!
# Relative entropy in two eigenbases

A pair of positive spectra and the change of basis between them
suffice for the estimate. Only the row and column squared norms
are used. A real-time pulse product is tested through its matrix
elements in the opposite order of the two bases.
-/

@[expose] public section
noncomputable section

open Filter Set Topology Complex

namespace Quench.Protocol

structure GibbsPair (J K : Type*) [Fintype J] [Fintype K] where
  p : J → ℝ
  q : K → ℝ
  overlap : J × K → ℂ
  positive : ∀ j, 0 < p j
  reference : ∀ k, 0 < q k
  prepared_mass : ∑ j, p j = 1
  reference_mass : ∑ k, q k = 1
  row : ∀ j, ∑ k, ‖overlap (j,k)‖^2 = 1
  column : ∀ k, ∑ j, ‖overlap (j,k)‖^2 = 1

namespace GibbsPair

variable {J K : Type*} [Fintype J] [Fintype K] (G : GibbsPair J K)

def logRatio (t : J × K) := Real.log (G.q t.2 / G.p t.1)

def weight (t : J × K) := G.p t.1

def entropy := ∑ t, G.weight t * ‖G.overlap t‖^2 * (-G.logRatio t)

def reading (v : J × K → ℂ) (e : ℝ) :=
  ∑ t, ((G.p t.1 ^ (1-e) * G.q t.2 ^ e : ℝ) : ℂ) * G.overlap t * v t

theorem reading_zero (v : J × K → ℂ) :
    G.reading v 0 = ∑ t, (G.p t.1 : ℂ) * G.overlap t * v t := by simp [reading]

theorem weight_nonnegative (t : J × K) : 0 ≤ G.weight t := (G.positive t.1).le

theorem mass_transport :
    ∑ t, G.weight t * ‖G.overlap t‖^2 * Real.exp (G.logRatio t) =
       ∑ t, G.weight t * ‖G.overlap t‖^2 := by
  have he (t : J × K) : G.weight t * ‖G.overlap t‖^2 * Real.exp (G.logRatio t) =
      G.q t.2 * ‖G.overlap t‖^2 := by
    rw [logRatio,Real.exp_log (div_pos (G.reference _) (G.positive _)),weight]
    field [ne_of_gt (G.positive t.1)]
  simp only [he]
  simp only [Fintype.sum_prod_type,weight]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum,G.column,G.row,mul_one,G.prepared_mass,G.reference_mass]

theorem entropy_nonnegative : 0 ≤ G.entropy := by
  have h (t : J × K) :
      G.weight t * ‖G.overlap t‖^2 -
        G.weight t * ‖G.overlap t‖^2 * Real.exp (G.logRatio t) ≤
          G.weight t * ‖G.overlap t‖^2 * (-G.logRatio t) := by
    rw [← mul_one_sub]
    exact mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (G.logRatio t)])
      (mul_nonneg (G.weight_nonnegative _) (sq_nonneg _))
  simpa [entropy,Finset.sum_sub_distrib,G.mass_transport] using
    Finset.sum_le_sum (s := Finset.univ) (fun t _ => h t)

theorem reading_error (v : J × K → ℂ) (e : ℝ) :
    G.reading v e - G.reading v 0 = thermalChange G.weight G.logRatio G.overlap v e := by
  rw [G.reading_zero,reading,thermalChange,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro t _
  have he : G.p t.1 ^ (1-e) * G.q t.2 ^ e =
      G.weight t * Real.exp (e * G.logRatio t) := by
    rw [weight,logRatio,mul_comm e,Real.exp_mul,
      Real.exp_log (div_pos (G.reference _) (G.positive _)),Real.div_rpow (G.reference _).le
        (G.positive _).le,Real.rpow_sub (G.positive _) _ _,Real.rpow_one]
    ring
  rw [he,weight]
  push_cast
  ring

theorem bounded_test {v : J × K → ℂ} (hv : ∀ j, ∑ k, ‖v (j,k)‖^2 ≤ 1) :
    ∑ t, G.weight t * ‖v t‖ ^ 2 ≤ 1 := by
  rw [Fintype.sum_prod_type,← G.prepared_mass]
  apply Finset.sum_le_sum
  intro j _
  simp only [weight,← Finset.mul_sum]
  exact mul_le_of_le_one_right (G.positive _).le (hv j)

theorem change_sq {v : J × K → ℂ} (hv : ∀ j, ∑ k, ‖v (j,k)‖^2 ≤ 1)
    {e : ℝ} (he : 0 ≤ e) (he' : e ≤ 1/2) :
    ‖G.reading v e - G.reading v 0‖^2 ≤ 2*e*G.entropy := by
  rw [G.reading_error]
  exact thermalChange_sq G.weight_nonnegative G.mass_transport.le le_rfl (G.bounded_test hv) he he'

end GibbsPair

end Quench.Protocol
end
