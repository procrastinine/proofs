import Kpz.YangianCorrected.WindowQuotient
import Kpz.YangianCorrected.WindowConstruction

/-!
# Physical unitary interval matrices and their analytic approximations

Every short nonempty interval uses its own compressed analytic matrix.
On the empty interval we use the identity. No compatibility is imposed
on the choices across different lengths.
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
variable [Nonempty α] {b : ℝ} {j : ℕ}

structure Intervals (F : Family ι (Mat α)) (t : Finset ι) (L : ℕ) (K : ℝ) (p s : ℕ) where
  value : ℕ → ℕ → ℂ → PairM (SymIdx 2 s) α
  valid : ∀ m n, m < n → n-m ≤ L →
    Approximation (F.stepSeries t m n (fun _ => 1)) p s (budget L K) (value m n)
  elsewhere : ∀ m n, ¬(m < n ∧ n-m ≤ L) → ∀ z, value m n z = 1

def Tested.intervals (h : F.Tested t r) (hw : F.Windows t L K)
    (hR : Ready L K b p s) : F.Intervals t L K p s where
  value m n := if h' : m < n ∧ n-m ≤ L then
    (h.approximation hw hR h'.1.le h'.2).choose else fun _ => 1
  valid m n hm hn := by
    rw [dite_eq_left (And.intro hm hn)]
    exact (h.approximation hw hR hm.le hn).choose_spec
  elsewhere m n hmn z := by rw [dite_eq_right hmn]

namespace Intervals

variable (U : F.Intervals t L K p s) {u : ℝ}

omit [Nonempty α] in
def realRows (hu : |u| ≤ 1/2) : Window.Steps (PairM (SymIdx 2 s) α) :=
  fun m n => ⟨U.value m n u,by
    by_cases h : m < n ∧ n-m ≤ L
    · exact (U.valid _ _ h.1 h.2).unit _ hu
    rw [U.elsewhere _ _ h]
    exact one_mem _⟩

omit [Nonempty α] in
theorem empty (hu : |u| ≤ 1/2) (m : ℕ) : U.realRows hu m m = 1 :=
  Subtype.ext (U.elsewhere _ _ (by simp) _)

omit [Nonempty α] in
theorem inverse_unit {A : Type*} [Ring A] [StarRing A] (V : unitary A) :
    Ring.inverse (V : A) = (V⁻¹ : unitary A) :=
  Ring.inverse_unit (Unitary.toUnits V)

theorem change (h : F.Tested t r) (hw : F.Windows t L K)
    (hR : Ready L K b p s) (hu : |u| ≤ 1/2) (ha : |u| < b)
    (hm : m < j) (hn : j+1-m ≤ L) :
    ‖F.model t p s m (j+1) u * Ring.inverse (F.model t p s m j u) -
      Window.quotient (U.realRows hu) m j‖ ≤ 10 * error p s (budget L K) := by
  have hmj : j-m ≤ L := by omega
  obtain ⟨h₁,h₂⟩ := near_inverse (h.model_near hw hR hm.le hmj
    (z:=(u:ℂ)) (by simpa using ha))
  let X := U.realRows hu m (j+1)
  let Y := U.realRows hu m j
  have hxy : ‖(X : PairM (SymIdx 2 s) α) * Ring.inverse (Y : PairM (SymIdx 2 s) α)‖ ≤ 4 := by
    rw [inverse_unit,CStarRing.norm_coe_unitary_mul,CStarRing.norm_coe_unitary]
    norm_num
  have hx := quotient_estimate (X:=F.model t p s m (j+1) u) (W:=1)
    (ε:=error p s (budget L K)) h₁ Unitary.isUnit_coe h₂ hxy
    (by rw [mul_one,norm_sub_rev]; exact
      (U.valid m (j+1) (by omega) hn).close u (by simpa using hu))
    (by rw [mul_one,norm_sub_rev]; exact (U.valid m j hm hmj).close u (by simpa using hu))
  rw [inverse_unit] at hx
  exact hx

end Intervals
end Cartesian.Family
end Kpz.Yangian.Corrected
