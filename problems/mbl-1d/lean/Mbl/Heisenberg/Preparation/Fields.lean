module

public import Mbl.Heisenberg.Preparation.Size

/-!
# The field Hamiltonian and its coordinate directions
-/

@[expose] public section
noncomputable section

namespace Mbl.Heisenberg

open Finset Matrix Mbl.Memory Mbl.Intervals Mbl.Probability.Front MeasureTheory
open scoped Matrix.Norms.L2Operator

namespace Rotation

open Spectral Metric Filter
open scoped Topology

namespace CoreProblem

variable {u : ℝ} {r : ℕ} {I M J : Finset ℤ} {x y ω v : Sample} {a b : ℝ}
variable (P : CoreProblem u I M J) (h : Size u r J)

/-- The diagonal field Hamiltonian in units of W. -/
def fieldOp (I : Finset ℤ) (x : Sample) : Op I := realDiag (energy I 1 x)

lemma field_linear (I : Finset ℤ) (x v : Sample) (a : ℝ) :
    fieldOp I (x + a • v) = fieldOp I x + (a:ℂ) • fieldOp I v := by
  ext s t
  by_cases he : s = t
  · subst t
    simp only [fieldOp,realDiag,Matrix.add_apply,Matrix.smul_apply,diagonal_apply_eq,
      smul_eq_mul,← Complex.ofReal_mul,← Complex.ofReal_add]
    apply Complex.ofReal_injective.eq_iff.mpr
    simp only [energy,Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun _ _ => ?_
    ring
  · simp [fieldOp,realDiag,he]

lemma field_sub (I : Finset ℤ) (x y : Sample) :
    fieldOp I x - fieldOp I y = fieldOp I (x-y) := by
  simpa [sub_eq_add_neg] using (field_linear I x y (-1)).symm

lemma field_norm (I : Finset ℤ) (x : Sample) :
    ‖fieldOp I x‖ ≤ ∑ i ∈ I, |x i| := by
  rw [fieldOp,realDiag,Matrix.l2_opNorm_diagonal,← sum_coe_sort]
  refine (pi_norm_le_iff_of_nonneg (sum_nonneg fun _ _ => abs_nonneg _)).mpr fun s => ?_
  rw [Complex.norm_real,Real.norm_eq_abs,energy]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  rw [one_mul,abs_mul,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  have h₁ : |Ising.spin i s| = 1 := by unfold Ising.spin; split <;> simp
  rw [h₁,mul_one]
  linarith [abs_nonneg (x i)]

lemma field_max (I : Finset ℤ) (hx : ∀ z ∈ I, |x z| ≤ a) :
    ‖fieldOp I x‖ ≤ I.card * a :=
  (field_norm I x).trans ((sum_le_card_nsmul _ _ _ hx).trans_eq (nsmul_eq_mul _ _))

def axis (z : ℤ) : Sample := fun j => if j=z then 1 else 0

lemma axis_le (i z : ℤ) : |axis i z| ≤ 1 := by unfold axis; split <;> simp

lemma axis_norm (I : Finset ℤ) (i : ↥I) : ‖fieldOp I (axis i)‖ ≤ 1 := by
  refine (field_norm _ _).trans ?_
  rw [sum_eq_single_of_mem i.val i.property]
  · simp [axis]
  exact fun _ _ he => by simp [axis,he]

lemma field_axes (I : Finset ℤ) (v : Sample) :
    fieldOp I v = ∑ i : ↥I, (v i:ℂ) • fieldOp I (axis i) := by
  ext s t
  rw [Matrix.sum_apply]
  by_cases he : s = t
  · subst t
    have h₁ (i : ↥I) : energy I 1 (axis i) s = 1 / 2 * Ising.spin i s := by
      rw [energy,sum_eq_single_of_mem i (mem_univ _)]
      · simp [axis]
      intro j _ hj
      simp [axis,show j.val ≠ i.val from fun h => hj (Subtype.ext h)]
    simp only [fieldOp,realDiag,Matrix.smul_apply,diagonal_apply_eq,h₁,smul_eq_mul,
      ← Complex.ofReal_mul,← Complex.ofReal_sum]
    apply Complex.ofReal_injective.eq_iff.mpr
    exact sum_congr rfl fun _ _ => by ring
  · simp [fieldOp,realDiag,he]

lemma shifted (x v : Sample) (t s : ℝ) :
    x + t • v + s • v = x + (t+s) • v := by rw [add_smul,add_assoc]

lemma field_displacement {x y : Sample} (hv : ∀ z ∈ J, |v z| ≤ 1)
    (hc : y = x + a • v) (z : ℤ) (hz : z ∈ J) : |y z-x z| ≤ |a| := by
  rw [hc,Pi.add_apply,add_sub_cancel_left,Pi.smul_apply,smul_eq_mul,abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (hv z hz)

lemma near_domain (hx : x ∈ P.active) (hy : ∀ z ∈ J, |y z - x z| ≤ u^(-200:ℤ)) :
    y ∈ P.domain := by
  exact P.margin _ hx y (fun z hz => by simpa only [_root_.zpow_neg,zpow_ofNat] using hy z hz)

lemma Along.norm {Λ : Finset ℤ} {X : Sample → Op Λ} {G : Set Sample}
    (ha : Along X G x v a b) (ha' : 0 < a) (hx : x ∈ G) : ‖X x‖ ≤ b := by
  obtain ⟨Y,_,hY,hy⟩ := ha
  have he := hy 0 (by simpa) (by simpa)
  simp only [Complex.ofReal_zero,zero_smul,add_zero] at he
  exact he ▸ hY 0 (mem_ball_self ha')

include h

lemma V_norm {x : Sample} (hx : x ∈ P.domain) : ‖P.V x‖ ≤ u^(-900:ℤ) := by
  have hu := h.pos
  rw [_root_.zpow_neg,zpow_ofNat]
  exact Along.norm (P.V_along x hx 0 (by simp)) (by positivity) hx

include P in
lemma field_small (hx : ∀ z ∈ I, |x z| ≤ 1) : ‖fieldOp I x‖ ≤ u := by
  exact (field_max I hx).trans (by simpa using h.card_le P.left_subset : (I.card:ℝ)*1 ≤ u)

end CoreProblem

end Rotation

end Mbl.Heisenberg
