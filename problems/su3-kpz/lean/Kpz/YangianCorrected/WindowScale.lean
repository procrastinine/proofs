import Kpz.YangianCorrected.ActionScale

/-!
# Coefficients on all short windows of a chain

The bound depends on the length of a window, the size of its spins
and the sum of the norms of its corrections. It allows the ambient
Hilbert space and the total number of windows to vary freely.
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport.Auxiliary Kpz.ThermalVertex Kpz.ThermalState
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.Yangian.Corrected
open Axis

variable {A : Type} [NormedRing A] [NormedAlgebra ℂ A] {K : ℝ}
    {m n L : ℕ} {S : ℕ → Triple A}

omit [NormedAlgebra ℂ A] in
lemma total_bound (hK : 0 ≤ K) (hl : n-m ≤ L)
    (hs : ∀ x ∈ Ico m n, ∀ a, ‖S x a‖ ≤ K) (a : Axis) :
    ‖total S m n a‖ ≤ L * K := by
  rw [total,Finset.sum_apply]
  refine (norm_sum_le ..).trans ((sum_le_sum (fun x hx => hs x hx a)).trans ?_)
  rw [sum_const,nsmul_eq_mul,Nat.card_Ico]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hl) hK

omit [NormedAlgebra ℂ A] in
lemma ordered_bound (hK : 0 ≤ K) (hl : n-m ≤ L)
    (hs : ∀ x ∈ Ico m n, ∀ a, ‖S x a‖ ≤ K) (a : Axis) :
    ‖ordered S m n a‖ ≤ L * (4 * (L*K) * K) := by
  have hh (y) (hy : y ∈ Ico m n) : ‖twist (total S m y) (S y) a‖ ≤ 4 * (L*K) * K := by
    have hy' := mem_Ico.mp hy
    exact twist_size (total_bound hK (by omega : y-m ≤ L)
      (fun x hx => hs x (mem_Ico.mpr ⟨(mem_Ico.mp hx).1,(mem_Ico.mp hx).2.trans hy'.2⟩)))
      (hs y hy) a
  rw [ordered,Finset.sum_apply]
  refine (norm_sum_le ..).trans ((sum_le_sum hh).trans ?_)
  rw [sum_const,nsmul_eq_mul,Nat.card_Ico]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hl) (by positivity)

namespace Cartesian

lemma basis_bound {X : Cartesian A} (h : ∀ i, ‖X i‖ ≤ K) (a : Axis) :
    ‖basis X a‖ ≤ 2*K := by
  have hi : ‖Complex.I • X 1‖ ≤ K := by rw [norm_smul,Complex.norm_I,one_mul]; exact h 1
  rw [two_mul]
  cases a with
  | e => exact (norm_add_le ..).trans (add_le_add (h _) hi)
  | f => exact (norm_sub_le ..).trans (add_le_add (h _) hi)
  | h => exact (norm_add_le ..).trans (add_le_add (h _) (h _))

lemma double_bound (X : Cartesian A) (a : Axis) : ‖double X a‖ ≤ 4*‖X‖ := by
  have hh : ‖level X a‖ ≤ 2*‖X‖ := by
    rw [level,Pi.smul_apply,norm_smul,norm_neg,Complex.norm_I,one_mul]
    exact basis_bound (fun i => norm_le_pi_norm X i) _
  rw [double,Pi.add_apply]
  exact (norm_add_le ..).trans ((add_le_add hh hh).trans_eq (by ring))

end Cartesian

def budget (L : ℕ) (K : ℝ) :=
  let Q := (L:ℝ) * (2*K)
  let P := (L:ℝ) * (4*Q*(2*K))
  max 1 (4 * (4 * (2 * (P+16*Q) + 2*(4*K))))

namespace Cartesian.Family

variable {ι α : Type} [Fintype α] [DecidableEq α] [Nonempty α]
    {F : Family ι (Mat α)} {t : Finset ι}

structure Bounded (F : Family ι (Mat α)) (m n : ℕ) (t : Finset ι) (L : ℕ) (K : ℝ) : Prop where
  size : 0 ≤ K
  length : n-m ≤ L
  spins : ∀ x ∈ Ico m n, ∀ i, ‖F.S x i‖ ≤ K
  terms : ∑ i ∈ t, ‖F.z i‖ ≤ K

open Fundamental

lemma Bounded.cost (h : F.Bounded m n t L K) :
    4*scaleCost (Corrected.total F.encoded.site m n) (ordered F.encoded.site m n)
      t F.encoded.term ≤ budget L K := by
  have hs (x) (hx : x ∈ Ico m n) (a) : ‖F.encoded.site x a‖ ≤ 2*K :=
    basis_bound (h.spins x hx) a
  have hK := h.size
  have hh : ∀ a, ∑ i ∈ t, ‖F.encoded.term i a‖ ≤ 4*K := by
    intro a
    refine (sum_le_sum (fun i _ => double_bound (F.z i) a)).trans ?_
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left h.terms (by norm_num)
  exact le_trans (mul_le_mul_of_nonneg_left (scaleCost_le_uniform
    (total_bound (by positivity) h.length hs) (ordered_bound (by positivity) h.length hs)
      hh) (by norm_num)) (le_max_right ..)

theorem Bounded.majorant (h : F.Bounded m n t L K) (hc : F.Hermitian) (hmn : m ≤ n)
    (hs : ∀ i ∈ t, m ≤ F.lo i ∧ F.hi i ≤ n) (ht : ∀ c, F.test m n t c)
    {c : ι → ℂ} {R : ℝ} (hR : 1 ≤ R) (hb : ∀ i ∈ t, ‖c i‖ ≤ R) (k : ℕ) :
    ‖physical (F.encoded.passage m n t c) k‖ ≤ Doublet.majorant (budget L K) R k := by
  have ha := action_estimate (Corrected.total F.encoded.site m n)
    (ordered F.encoded.site m n) t F.encoded.term c hR hb
  exact (passage_solution hc hmn hs ht c).bound hR (le_max_left ..)
    h.cost (fun i k => (ha i k).1) (fun i k => (ha i k).2) k

end Cartesian.Family
end Kpz.Yangian.Corrected
