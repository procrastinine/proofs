import Kpz.ThermalCorrected.ConnectedSweep
import Kpz.YangianCorrected.CellSigns

/-!
# The scalar transfer for a connected block of cells

A spin expectation determines the scalar uniquely. Its first two
orders agree for every pattern of joined and separated cells. Hence
a nonempty list of joins contributes only to third and higher orders.
-/

noncomputable section
namespace Kpz.ThermalTransport.FiniteRow.SpinMoment

open Kpz.Yangian Kpz.Yangian.Corrected Kpz.Yangian.Corrected.Symmetric
open Kpz.Lax Kpz.LaxFamily Kpz.ThermalCurrent Matrix Complex PowerSeries
open scoped Kronecker Matrix.Norms.L2Operator
attribute [local instance 100] LieRing.ofAssociativeRing

variable {ι α : Type} [Fintype α] [DecidableEq α]
    {F : Cartesian.Family ι (Mat α)} {t : Finset ι} {r m l n s p L : ℕ}
open Cartesian Conjugation

open Kpz.Yangian.Corrected.Symmetric.Rotation
open Metric Ring
variable [Nonempty α] {K b : ℝ} {z : ℂ}


open Kpz.CurrentBound Kpz.ThermalTransport.Auxiliary
open scoped MatrixOrder ComplexOrder

variable {P : Mat α}

open CellWord Window
variable {d k : ℕ} {c : List ℕ} {u : ℝ}


def spinTest (s : ℕ) : Mat (SymIdx 2 s) →ₗ[ℂ] ℂ :=
  (((s:ℂ)*(s+2)/12)⁻¹) • (ntrL _).comp (LinearMap.mul ℂ _ (spin s 2))

lemma spinTest_axis (hs : 0 < s) : spinTest s (spin s 2) = 1 := by
  change (((s:ℂ)*(s+2)/12)⁻¹) * variance (ntrL _) (spin s) = _
  rw [register_variance,inv_mul_cancel₀]
  simpa using Complex.ofReal_ne_zero.mpr (by positivity : ((s:ℝ)*(s+2)/12) ≠ 0)

omit [Nonempty α] in
def scalar (P : Mat α) (s : ℕ) : PairM (SymIdx 2 s) α →ₗ[ℂ] ℂ :=
  (spinTest s).comp (contract P)

omit [Nonempty α] in
lemma scalar_eq (hs : 0 < s) {X : PairM (SymIdx 2 s) α} {e : ℂ}
    (he : contract P X = e • spin s 2) : scalar P s X = e := by
  rw [scalar,LinearMap.comp_apply,he,map_smul,spinTest_axis hs]
  simp

theorem connected_scalar (U : F.Intervals t L K p s) (hb : Disc (budget L K) b)
    (h : F.Tested t r) (hs : 0 < s)
    (hu : |u| ≤ 1/2) (hz : ‖(u:ℂ)‖ < b) (hl : l+d ≤ k) (ht : ∀ j ∈ c, d ≤ j)
    (hQ : ∀ i, Commute P (Q F.S l (k+c.sum) i)) :
    let X := connected U hu d l k c
    contract P X = scalar P s X • spin s 2 := by
  dsimp only
  rw [connected_expand U hb hu hz hl ht,map_sum,map_sum,Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro i _
  obtain ⟨e,he⟩ := scalar_sweep U hb h hs (memory d k c i)
    (show l ≤ k+c.sum by omega) hQ hz
  rw [map_zsmul,map_zsmul,scalar_eq hs he,he,smul_assoc]

theorem connected_scalar_bound [DecidableEq ι] (U : F.Intervals t L K p s)
    (h : F.Tested t r) (hw : F.Windows t L K) (hR : Ready L K b p s)
    (hs : 4 ≤ s) (hp : 0 < p) (hd : 0 < d) (hr : 2*p*r ≤ d) (hL : 2*d+1 ≤ L)
    (hu : |u| ≤ 1/2) (ha : |u| ≤ b/2)
    {b' : ℝ} (hb : Disc (budget L K) b') (hz : ‖(u:ℂ)‖ < b')
    (hl : l+d ≤ k) (ht : ∀ j ∈ c, d ≤ j)
    (hP : 0 ≤ P) (hn : ntr P = 1) (hQ : ∀ i, Commute P (Q F.S l (k+c.sum) i)) :
    ‖scalar P s (connected U hu d l k c)‖ ≤
      (2 * (Family.joinCost L p d K / s))^c.length := by
  have hs₀ : 0 < s := by omega
  have h₀ : 0 < ‖spin s 2‖ := lt_of_lt_of_le (by positivity) (register_floor s)
  have he := (contract_norm hP hn _).trans
    (connected_bound U h hw hR hs hp hd hr hL hu ha (by omega : d ≤ k) ht l)
  have hc := connected_scalar U hb h hs₀ hu hz hl ht hQ
  dsimp only at hc
  rw [hc,norm_smul] at he
  exact (mul_le_mul_iff_left₀ h₀).mp he

theorem connected_estimate (U : F.Intervals t L K p s) (hb : Disc (budget L K) b)
    (h : F.Tested t r) (hw : F.Windows t L K) (hs : 0 < s) (hp : 2 ≤ p) (hL : d+1 ≤ L)
    (hu : |u| ≤ 1/2) (hl : l+d ≤ k) (ht : ∀ j ∈ c, d ≤ j)
    (hP : 0 ≤ P) (hn : ntr P = 1) (hQ : ∀ i, Commute P (Q F.S l (k+c.sum) i))
    {a : ℝ} (ha : 0 < a) (hab : a ≤ b/2) (hz : |u| < a) :
    let M := traceBudget L K a (k+c.sum-l)
    let v := variance (state P) (Q F.S l (k+c.sum))
    ‖scalar P s (connected U hu d l k c) -
        (if c.length = 0 then 1 - 4*v*(u:ℂ)^2/(s:ℂ)^2 else 0)‖ ≤
      2^c.length * (8*M/(s:ℝ)^2*(|u|/a)^3) := by
  dsimp only
  have hz' : ‖(u:ℂ)‖ < a := by simpa
  rw [connected_expand U hb hu (by linarith) hl ht,map_sum]
  simp_rw [map_zsmul]
  apply signed_error
  intro i
  obtain ⟨e,he,h₁,-⟩ := short_measurement U hb h hw hs hp (memory d k c i)
    (fun j => (Nat.add_le_add_right (memory_le ..) _).trans hL)
    (show l ≤ k+c.sum by omega) hP hn hQ ha hab hz'
  rw [scalar_eq hs he,sub_sub_eq_add_sub,add_sub_right_comm]
  simpa using h₁

end Kpz.ThermalTransport.FiniteRow.SpinMoment

