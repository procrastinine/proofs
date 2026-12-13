module

public import Quench.Potts.RingProduct

/-!
# Closing a row of auxiliary matrices

After expanding the matrix product as a sum over paths, the auxiliary
trace identifies the last colour with the first. This gives a sum over
periodic configurations. For the physical transfer it produces exactly
the prescribed staggering at the boundary as well as in the bulk.
-/

@[expose] public section
noncomputable section

open Finset Matrix
namespace Quench.Potts

variable {C K : Type*} [Fintype C] [DecidableEq C] [CommSemiring K] {n : ℕ}

omit [Fintype C] [DecidableEq C] in
private theorem snoc_cons (p : Fin n → C) (x y : C) :
    @Fin.snoc (n+1) (fun _ => C) (@Fin.cons n (fun _ => C) x p) y =
      @Fin.cons (n+1) (fun _ => C) x (@Fin.snoc n (fun _ => C) p y) := by
  ext i
  induction i using Fin.cases with
  | zero =>
    rw [show (0 : Fin (n + 2)) = (0 : Fin (n+1)).castSucc from rfl, Fin.snoc_castSucc,
      Fin.cons_zero]
    rfl
  | succ i =>
    rw [Fin.cons_succ]
    induction i using Fin.lastCases with
    | last =>
      rw [show (Fin.last n).succ = Fin.last (n+1) from rfl, Fin.snoc_last, Fin.snoc_last]
    | cast i =>
      rw [show i.castSucc.succ = i.succ.castSucc from rfl, Fin.snoc_castSucc,
        Fin.snoc_castSucc, Fin.cons_succ]

theorem ringProduct_succ {A : Type*} [Monoid A] (M : Fin (n+1) → A) :
    ringProduct M = M 0 * ringProduct (fun i => M i.succ) := by
  simp only [ringProduct, List.ofFn_succ, List.prod_cons]

/-- The endpoints are fixed and only the interior colours are summed. -/
theorem ringProduct_apply (M : Fin (n+1) → Matrix C C K) (j k : C) :
    ringProduct M j k =
      ∑ f : Fin n → C, ∏ i, M i (@Fin.cons n (fun _ => C) j f i)
                                  (@Fin.snoc n (fun _ => C) f k i) := by
  induction n generalizing j with
  | zero => simp [ringProduct, List.ofFn_succ, Fin.snoc_zero]
  | succ n ih =>
    rw [ringProduct_succ, Matrix.mul_apply,
      ← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => C)),
      Fintype.sum_prod_type]
    refine sum_congr rfl fun z _ => ?_
    rw [ih, mul_sum]
    refine sum_congr rfl fun f _ => ?_
    conv_rhs => rw [Fin.prod_univ_succ]
    simp only [Fin.consEquiv_apply, snoc_cons, Fin.cons_zero, Fin.cons_succ]

theorem ringProduct_trace (hn : 0 < n) (M : Fin n → Matrix C C K) :
    (ringProduct M).trace =
      ∑ f : Fin n → C, ∏ i, M i (f i) (f (finRotate n i)) := by
  cases n with
  | zero => exact absurd hn (lt_irrefl _)
  | succ n =>
    rw [Matrix.trace, ← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => C)),
      Fintype.sum_prod_type]
    simp only [Matrix.diag_apply, ringProduct_apply, Fin.consEquiv_apply,
      Fin.snoc_eq_cons_rotate]

/-- The partial trace formula for two periodic transfers at independent
weights, over any commutative semiring and for any finite colour set. -/
theorem transfer_pair (hn : 0 < n) (u r : K) (a b : Fin n → C) :
    ((transfer C (finRotate n) u)ᵀ * transfer C (finRotate n) r) a b =
      (ringProduct fun i => auxiliary u r (a i) (b i)).trace := by
  rw [Matrix.mul_apply, ringProduct_trace hn,
    ← Equiv.sum_comp ((finRotate n).symm.arrowCongr (Equiv.refl C))]
  refine sum_congr rfl fun f _ => ?_
  simp only [Matrix.transpose_apply, transfer, auxiliary, Matrix.of_apply,
    Equiv.arrowCongr_apply, Equiv.symm_symm, Function.comp_apply, Equiv.refl_apply, prod_mul_distrib]
  rw [Equiv.prod_comp (finRotate n) (fun i =>
        1 + (Fintype.card C : K) * u * (if a i = f i then 1 else 0)),
      Equiv.prod_comp (finRotate n) (fun i =>
        1 + (Fintype.card C : K) * r * (if b i = f i then 1 else 0))]
  ac_rfl

end Quench.Potts
end
