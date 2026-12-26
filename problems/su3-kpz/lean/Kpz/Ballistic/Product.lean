import Kpz.Ballistic.Coupling
import Kpz.ThermalOrder.Drift

/-!
# Differentiating the ordered product

When a new gate is appended, the logarithmic derivative gains the
incoming coupling conjugated by the preceding product. Iteration
gives the additive observable whose variance was estimated above.
-/

noncomputable section

open Matrix Finset Filter Kpz.Lax Kpz.LaxFamily Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.ThermalState
open Kpz.ThermalState.Block Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.ThermalCurrent
open scoped Matrix.Norms.L2Operator Topology InnerProductSpace ComplexConjugate Kronecker

namespace Kpz.Ballistic

variable {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] {d m n : ℕ} [NeZero d]
open Kpz.ThermalDefect Kpz.Yangian
variable {η : Bond d} {β : ℝ} {ψ q : One d} {X E : Term α d} {b : Bool}
variable {R : Gate α d} {Q P : Matrix α α ℂ}
variable {F : ℝ → Gate α d} {u : ℝ}

omit [Nonempty α] [NeZero d] in
lemma term_derivative (i : Fin n) {f : ℝ → Term α d} {D : Term α d}
    (h : HasDerivAt f D u) :
    HasDerivAt (fun t => thA i (f t)) (thA i D) u := by
  let L : Term α d →L[ℝ] Joint α d n := Kpz.ThermalOrder.realMap (thA (α:=α) (d:=d) i).toLinearMap
  change HasDerivAt (L ∘ f) (L D) u
  exact L.hasFDerivAt.comp_hasDerivAt u h

omit [Nonempty α] [NeZero d] in
lemma gate_derivative (hd : DifferentiableAt ℝ (gateFn F) u) (i : Fin n) :
    HasDerivAt (fun t => (F t).Rg i)
      (-Complex.I • ((F u).Rg i * thA i (coupling F false u))) u := by
  have he : -Complex.I • ((F u).R * coupling F false u) = deriv (gateFn F) u := by
    simp only [coupling,Bool.false_eq_true,↓reduceIte,Matrix.mul_smul,← Matrix.mul_assoc,
      (F u).unit_right,Matrix.one_mul,smul_smul,neg_mul,Complex.I_mul_I,neg_neg,one_smul]
  rw [Gate.Rg,← map_mul,← map_smul,he]
  exact term_derivative i hd.hasDerivAt

omit [NeZero d] [Nonempty α] in
lemma append_visit (R : Gate α d) (X : Term α d) {k : ℕ} (hk : k < n) :
    (∑ i : Fin n, if i.val < k+1 then visit R X i else 0) =
      (∑ i : Fin n, if i.val < k then visit R X i else 0) + visit R X ⟨k,hk⟩ := by
  have he (i : Fin n) : (if i.val < k+1 then visit R X i else 0) =
      (if i.val < k then visit R X i else 0) +
      (if i = ⟨k,hk⟩ then visit R X i else 0) := by
    by_cases hi : i.val = k
    · obtain rfl : i = ⟨k,hk⟩ := Fin.ext hi
      simp
    simp [show i ≠ ⟨k,hk⟩ from fun e => hi (congrArg Fin.val e),
      show i.val < k+1 ↔ i.val < k by omega]
  simp_rw [he]
  rw [sum_add_distrib,sum_ite_eq',ite_eq_left (mem_univ _)]

omit [Nonempty α] [NeZero d] in
lemma prefix_derivative (hd : DifferentiableAt ℝ (gateFn F) u) (k : ℕ) (hk : k ≤ n) :
    HasDerivAt (fun t => (F t).Uk (r:=n) k)
      (-Complex.I • ((F u).Uk k * (∑ i : Fin n,
        if i.val < k then visit (F u) (coupling F false u) i else 0))) u := by
  induction k with
  | zero =>
    simp only [Gate.Uk,Nat.not_lt_zero,↓reduceIte,sum_const_zero,Matrix.mul_zero,smul_zero]
    exact hasDerivAt_const _ _
  | succ k ih =>
    have he := (gate_derivative hd (⟨k,hk⟩ : Fin n)).mul (ih (by omega))
    simp_rw [Gate.Uk_succ _ (show k < n from hk),append_visit _ _ (show k < n from hk)]
    convert he using 1
    simp only [visit,Matrix.mul_add,smul_add,Matrix.smul_mul,Matrix.mul_smul,
      Matrix.mul_assoc]
    rw [← Matrix.mul_assoc ((F u).Uk k) ((F u).Uk k)ᴴ,((F u).Uk_unitary k).2,
      Matrix.one_mul,add_comm]

omit [Nonempty α] [NeZero d] in
theorem pass_derivative (hd : DifferentiableAt ℝ (gateFn F) u) (n : ℕ) :
    HasDerivAt (fun t => (F t).Ug (r:=n))
      (-Complex.I • ((F u).Ug * passSum (F u) (coupling F false u) n)) u := by
  simpa only [Gate.Uk_eq_Ug,Fin.isLt,↓reduceIte,passSum] using
    prefix_derivative hd n (le_refl n)

end Kpz.Ballistic
