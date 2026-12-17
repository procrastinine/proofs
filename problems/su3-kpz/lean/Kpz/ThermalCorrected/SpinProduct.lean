import Kpz.ThermalCorrected.ImaginaryRatio
import Kpz.YangianCorrected.Windows

/-!
# Adding transported spins in a product of approximate rows

Pulling each summand back by the preceding rows would give an
isometry for an exact train. For an approximate train we use
the change of the Gibbs functional once per summand. This keeps
the cost additive as the number of registers grows.
-/

noncomputable section

open Matrix MeasureTheory Filter Finset Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Setting
open Kpz.Singlet Kpz.Rows Kpz.Yangian Kpz.ThermalState Kpz.ThermalTransport.Auxiliary
open scoped Topology InnerProductSpace ComplexConjugate Matrix.Norms.L2Operator

namespace Kpz.ThermalTransport.FiniteRow

variable {d n N r : ℕ} [NeZero d] {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]
    {η : Bond d} {B β t v C ρ : ℝ}

open Kpz.ThermalCurrent Kpz.Yangian.Corrected.Window Weighted

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {q : One d}
    {H J : M ι} {a m : ℕ} {ε : ℝ}

variable {U : ℕ → unitary (M ι)} {K A : ℕ → M ι} {l : ℕ}

omit [Nonempty ι] in
theorem product_train (U : ℕ → unitary (M ι)) (K : ℕ → M ι) (l : ℕ) :
    ‖(product U 0 l : M ι)*K 0 - K l*(product U 0 l : M ι)‖ ≤
      ∑ j ∈ range l, ‖(U j:M ι)*K j-K (j+1)*(U j:M ι)‖ := by
  induction l with
  | zero => simp [product]
  | succ l ih =>
    rw [product_step U (Nat.zero_le _),sum_range_succ,Submonoid.coe_mul]
    let V : M ι := (product U 0 l : M ι)
    have he : (U l:M ι)*V*K 0-K (l+1)*((U l:M ι)*V) =
        (U l:M ι)*(V*K 0-K l*V) + ((U l:M ι)*K l-K (l+1)*(U l:M ι))*V := by
      rw [mul_sub,sub_mul,mul_assoc,mul_assoc,mul_assoc]; abel
    rw [he]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [CStarRing.norm_coe_unitary_mul]; exact ih
    · exact (CStarRing.norm_mul_coe_unitary ..).le

theorem product_spin (hh : ∀ j < l, (K j)ᴴ = K j)
    (he : ∀ j < l,
      2*|β| *(∑ k ∈ range j, ‖(U k:M ι)*K k-K (k+1)*(U k:M ι)‖) *
        ‖carried (U j) (A j) (A (j+1))‖^2 ≤ 1) :
    thermalNorm (K 0) β (carried (product U 0 l) (A 0) (A l)) ≤
      ∑ j ∈ range l, (thermalNorm (K j) β (carried (U j) (A j) (A (j+1))) + 1) := by
  induction l with
  | zero => simp [product,carried,conjugate,thermalNorm]
  | succ l ih =>
    have h₀ := hh 0 (Nat.succ_pos _)
    have hl := hh l (Nat.lt_succ_self _)
    have hp := ih (fun j hj => hh _ (by omega)) (fun j hj => he _ (by omega))
    have he' := (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (product_train U K l)
        (by positivity : 0 ≤ 2*|β|)) (sq_nonneg _)).trans (he l (Nat.lt_succ_self _))
    rw [product_step U (Nat.zero_le _),telescope _ _ (A l),sum_range_succ]
    exact (thermalNorm_add _ _ _ _ h₀).trans
      (add_le_add hp (thermal_shift h₀ hl _ _ he'))

theorem product_spin_free {F : M ι} {D : ℕ → ℝ} (hn : 1 ≤ N)
    (hf : Fᴴ = F) (hh : ∀ j < l, (K j)ᴴ = K j)
    (hc : 0 ≤ C) (hcj : ∀ j < l, ∀ t : ℝ, |t| ≤ |β| → ‖imaginary F t (F-K j)‖ ≤ C)
    (he : ∀ j < l,
      2*|β| *(∑ k ∈ range j, ‖(U k:M ι)*K k-K (k+1)*(U k:M ι)‖) *
        ‖carried (U j) (A j) (A (j+1))‖^2 ≤ 1)
    (hs : ∀ j < l, thermalNorm F β (carried (U j) (A j) (A (j+1))) ≤ D j*Real.sqrt N) :
    thermalNorm (K 0) β (carried (product U 0 l) (A 0) (A l)) ≤
      Real.exp (|β| * C)^2 * (∑ j ∈ range l, (D j+1)) * Real.sqrt N := by
  refine (product_spin hh he).trans ?_
  rw [mul_assoc,sum_mul,Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj => ?_
  have h₁ := hs j (mem_range.mp hj)
  have h₂ := strip_current hf (hh _ (mem_range.mp hj)) hc (hcj _ (mem_range.mp hj))
    (le_refl |β|) (carried (U j) (A j) (A (j+1)))
  rw [add_mul,mul_add,one_mul]
  exact add_le_add (h₂.1.trans (mul_le_mul_of_nonneg_left h₁ (sq_nonneg _)))
    (one_le_mul_of_one_le_of_one_le
      (one_le_pow₀ (Real.one_le_exp_iff.mpr (by positivity)))
      (Real.one_le_sqrt.mpr (by exact_mod_cast hn)))

end Kpz.ThermalTransport.FiniteRow

