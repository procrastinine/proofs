import Kpz.YangianCorrected.MarkedTrain
import Kpz.YangianCorrected.WindowExchange

/-!
# Local support and spin conservation of the end operators

An arbitrary observable in the commutant of the local spin generators
and the active corrections commutes with the entire interval matrix.
The same conclusion applies to the two Hermitian interactions.
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport.Auxiliary Kpz.ThermalVertex Kpz.ThermalState
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.Yangian.Corrected
open Axis

namespace Cartesian.Family

variable {ι α : Type} [Fintype α] [DecidableEq α]
variable {F : Family ι (Mat α)} {t : Finset ι} {m l k n L r p s : ℕ} {K : ℝ}

open Kpz.Yangian.Corrected.Symmetric Fundamental
variable [DecidableEq ι] {i : ι} {c : ℂ} {j : ℕ}

open Window Complex
variable {x : ℂ} {u b D : ℝ} {w d : ℕ} {H : Mat α} {o : ι}

section
variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    {D : A} {f : ℂ → A}

lemma commute_deriv (hf : Differentiable ℂ f) (h : ∀ z, Commute D (f z)) :
    Commute D (deriv f 0) := by
  have he : (fun z => D * f z) = (fun z => f z * D) := funext (fun z => (h z).eq)
  change D * deriv f 0 = deriv f 0 * D
  rw [← deriv_const_mul _ (hf 0),← deriv_mul_const (hf 0),he]

omit [NormedAlgebra ℂ A] in
lemma commute_inverse {Z : A} (h : Commute D Z) : Commute D (Ring.inverse Z) := by
  by_cases hu : IsUnit Z
  · change _ * _ = _ * _
    calc
      _ = (Ring.inverse Z * Z) * D * Ring.inverse Z := by
        rw [Ring.inverse_mul_cancel _ hu,one_mul]
      _ = _ := by rw [mul_assoc _ Z,← h.eq,mul_assoc, mul_assoc,
        Ring.mul_inverse_cancel _ hu,mul_one]
  rw [Ring.inverse_non_unit _ hu]
  exact Commute.zero_right _

end

omit [DecidableEq ι] in
structure Away (F : Family ι (Mat α)) (t : Finset ι) (m n : ℕ) (Y : Mat α) : Prop where
  site : ∀ x, m ≤ x → x < n → ∀ a, Commute Y (F.S x a)
  term : ∀ i ∈ F.active t m n, ∀ a, Commute Y (F.z i a)

variable {Y : Mat α}
omit [DecidableEq ι] in
lemma Away.adjoint (a : F.Away t m n Y) (h : F.Hermitian) : F.Away t m n Yᴴ where
  site j h₁ h₂ k := by
    change Commute (star Y) _
    rw [commute_star_comm,star_eq_conjTranspose,h.spin]
    exact a.site j h₁ h₂ k
  term u hu k := by
    change Commute (star Y) _
    rw [commute_star_comm,star_eq_conjTranspose,h.term]
    exact a.term u hu k

omit [DecidableEq ι] in
lemma Away.basis (a : F.Away t m n Y) :
    ∀ j, Commute Y (total F.encoded.site m n j) := by
  intro j
  rw [total,Finset.sum_apply]
  refine Commute.sum_right _ _ _ fun k hk => ?_
  have h₁ := a.site k (mem_Ico.mp hk).1 (mem_Ico.mp hk).2
  cases j
  · exact (h₁ 0).add_right ((h₁ 1).smul_right I)
  · exact (h₁ 0).sub_right ((h₁ 1).smul_right I)
  · exact (h₁ 2).add_right (h₁ 2)

omit [DecidableEq ι] in
lemma Away.parameter (a : F.Away t m n Y) (v : ι → ℂ) :
    ∀ j, Commute Y (F.encoded.parameter m n (F.active t m n) v j) := by
  let C := F.encoded.vary v
  have hu (Z : Cartesian (Mat α)) (he : ∀ j, Commute Y (Z j)) :
      Apart (fun _ => Y) (Cartesian.basis Z) := by
    intro _ j
    rw [Ring.lie_def,sub_eq_zero]
    cases j
    · exact (he 0).add_right ((he 1).smul_right I)
    · exact (he 0).sub_right ((he 1).smul_right I)
    · exact (he 2).add_right (he 2)
  have hb : Apart (fun _ => Y) (C.charge m n (F.active t m n)) := by
    refine C.outside_charge (fun j h₁ h₂ => hu _ (a.site j h₁ h₂)) ?_
    intro j hj
    have hc := (hu _ (a.term j hj)).smul (-I)
    exact (hc.add hc).smul (v j)
  exact fun j => ((apart_neg hb).mul Axis.e j)

omit [DecidableEq ι] in
theorem Intervals.passive (U : F.Intervals t L K p s) (h : F.Tested t r)
    (a : F.Away t m n Y) (hx : ‖x‖ ≤ 1/2) :
    Commute (siteHom (SymIdx 2 s) α Y) (U.value m n x) := by
  by_cases he : m < n ∧ n-m ≤ L
  · exact (U.valid m n he.1 he.2).passive (h.solution he.1.le _) (h.compact m n)
      a.basis (a.parameter _) hx
  rw [U.elsewhere m n he]
  exact Commute.one_right _

omit [DecidableEq ι] in
theorem Intervals.rotates (U : F.Intervals t L K p s) (h : F.Tested t r)
    (m n : ℕ) (hx : ‖x‖ ≤ 1/2) (a : Fin 3) :
    Commute (combinedSpin s (Q F.S m n) a) (U.value m n x) := by
  by_cases he : m < n ∧ n-m ≤ L
  · have hm := h.solution he.1.le (fun _ => 1)
    rw [← F.basis_Q] at hm
    exact (U.valid m n he.1 he.2).rotates hm (h.selfadjoint m n) hx a
  rw [U.elsewhere m n he]
  exact Commute.one_right _

end Cartesian.Family
end Kpz.Yangian.Corrected

