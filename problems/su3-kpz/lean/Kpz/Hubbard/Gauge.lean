import Kpz.Hubbard.PathSum
import Kpz.Hubbard.PairHom

/-!
# Signs of the hops

The matrix elements of a hop have signs because electrons anticommute. A sign for each state, which counts the pairs of a down electron on the left of an up electron, removes them. A second
sign for each state changes the sign of all hops. The exponential of the energy is then a sum over closed paths with nonnegative weights.
-/

noncomputable section
namespace Kpz.Hubbard
open Finset Matrix Kpz.Lax Kpz.ThermalState
open scoped Kronecker

/-- The number of down electrons, the number of electrons and the sign of an up electron. -/
def downs (p : Fin 4) : ℕ := if hasDown p then 1 else 0
def electrons : Fin 4 → ℕ := ![0,1,1,2]
def upSign (p : Fin 4) : ℤ := if hasUp p then -1 else 1

/-- The sign of a down electron on the left of an up electron. -/
def order (p q : Fin 4) : ℤ := if hasDown p ∧ hasUp q then -1 else 1

set_option maxRecDepth 100000 in
theorem kin_entry : ∀ p q p' q' : Fin 4, kin (p,q) (p',q') = if Hop p q p' q' then order p q*order p' q' else 0 := by decide +kernel

set_option maxRecDepth 100000 in
theorem hop_signs : ∀ p q p' q' : Fin 4, Hop p q p' q' → downs p+downs q = downs p'+downs q' ∧ upSign p*upSign p'*(upSign q*upSign q') = 1 ∧
    upSign q^downs p*upSign q'^downs p' = order p q*order p' q' ∧ electrons p+electrons q = electrons p'+electrons q' ∧ (electrons q+electrons q')%2 = 1 := by decide +kernel

theorem upSign_sq (p : Fin 4) : upSign p*upSign p = 1 := by revert p; decide

variable {k : ℕ}

/-- The sign of a state from the order of the electrons. -/
def orderSign (a : State k) : ℤ := ∏ z, upSign (a z)^leftSum (fun y => downs (a y)) z
/-- The sign of a state that changes the sign of all hops if `r` is minus one. -/
def hopSign (r : ℤ) (a : State k) : ℤ := ∏ z : Fin (k+1), r^(z.val*electrons (a z))

theorem power_even {r : ℤ} (hr : r*r = 1) (j : ℕ) : r^(j+j) = 1 := by rw [pow_add,← mul_pow,hr,one_pow]

theorem orderSign_sq (a : State k) : orderSign a*orderSign a = 1 := by
  rw [orderSign,← prod_mul_distrib]
  exact prod_eq_one fun z _ => by rw [← mul_pow,upSign_sq,one_pow]

theorem hopSign_sq {r : ℤ} (hr : r*r = 1) (a : State k) : hopSign r a*hopSign r a = 1 := by
  rw [hopSign,← prod_mul_distrib]
  exact prod_eq_one fun z _ => by rw [← mul_pow,hr,one_pow]

theorem orderSign_hop {x : Fin k} {a b : State k} (h : HopAt x a b) : orderSign a*orderSign b = order (a x.castSucc) (a x.succ)*order (b x.castSucc) (b x.succ) := by
  obtain ⟨h₁,h₂,h₃,_,_⟩ := hop_signs _ _ _ _ h.2
  have hne : x.castSucc ≠ x.succ := Fin.castSucc_lt_succ.ne
  have hd {y : Fin (k+1)} (hy : y ≠ x.succ) : leftSum (fun y => downs (a y)) y = leftSum (fun y => downs (b y)) y :=
    leftSum_bond (fun z hz hz' => by rw [h.1 z hz hz']) h₁ hy
  rw [orderSign,orderSign,← prod_mul_distrib,prod_eq_mul x.castSucc x.succ hne (fun z _ hz => ?_) (fun hh => (hh (mem_univ _)).elim) (fun hh => (hh (mem_univ _)).elim)]
  · rw [leftSum_succ,leftSum_succ,← hd hne,pow_add,pow_add,← h₃]
    generalize leftSum (fun y => downs (a y)) x.castSucc = D
    calc _ = (upSign (a x.castSucc)*upSign (b x.castSucc)*(upSign (a x.succ)*upSign (b x.succ)))^D*(upSign (a x.succ)^downs (a x.castSucc)*upSign (b x.succ)^downs (b x.castSucc)) := by
          simp only [mul_pow]
          ring
      _ = _ := by rw [h₂,one_pow,one_mul]
  · rw [hd hz.2,h.1 z hz.1 hz.2,← mul_pow,upSign_sq,one_pow]

theorem hopSign_hop {r : ℤ} (hr : r*r = 1) {x : Fin k} {a b : State k} (h : HopAt x a b) : hopSign r a*hopSign r b = r := by
  obtain ⟨_,_,_,h₁,h₂⟩ := hop_signs _ _ _ _ h.2
  have hne : x.castSucc ≠ x.succ := Fin.castSucc_lt_succ.ne
  rw [hopSign,hopSign,← prod_mul_distrib,prod_eq_mul x.castSucc x.succ hne (fun z _ hz => ?_) (fun hh => (hh (mem_univ _)).elim) (fun hh => (hh (mem_univ _)).elim)]
  · obtain ⟨j,hj⟩ : ∃ j, electrons (a x.succ)+electrons (b x.succ) = j+j+1 := ⟨(electrons (a x.succ)+electrons (b x.succ))/2,by omega⟩
    rw [← pow_add,← pow_add,← pow_add,Fin.val_castSucc,Fin.val_succ]
    have e : x.val*electrons (a x.castSucc)+x.val*electrons (b x.castSucc)+((x.val+1)*electrons (a x.succ)+(x.val+1)*electrons (b x.succ)) =
        (x.val*(electrons (a x.castSucc)+electrons (a x.succ))+j)+(x.val*(electrons (a x.castSucc)+electrons (a x.succ))+j)+1 := by
      calc _ = x.val*(electrons (a x.castSucc)+electrons (a x.succ))+x.val*(electrons (b x.castSucc)+electrons (b x.succ))+(electrons (a x.succ)+electrons (b x.succ)) := by ring
        _ = _ := by rw [← h₁,hj]; ring
    rw [e,pow_succ,power_even hr,one_mul]
  · rw [h.1 z hz.1 hz.2,← mul_pow,hr,one_pow]

/-- The sign of a state. -/
def gauge (r : ℤ) (a : State k) : ℤ := orderSign a*hopSign r a

theorem gauge_sq {r : ℤ} (hr : r*r = 1) (a : State k) : gauge r a*gauge r a = 1 := by
  rw [gauge,mul_mul_mul_comm,orderSign_sq,hopSign_sq hr,one_mul]

theorem gauge_hop {r : ℤ} (hr : r*r = 1) {x : Fin k} {a b : State k} (h : HopAt x a b) :
    gauge r a*gauge r b = r*(order (a x.castSucc) (a x.succ)*order (b x.castSucc) (b x.succ)) := by
  rw [gauge,gauge,mul_mul_mul_comm,orderSign_hop h,hopSign_hop hr h,mul_comm]

/-- The matrix elements of an integer matrix on two neighbouring sites of a chain. -/
theorem pairHom_entry (x : Fin k) (X : Pair) (a b : State k) : pairHom (n:=k+1) (x:=x.val) (by omega) X a b =
    if ∀ z, z ≠ x.castSucc → z ≠ x.succ → a z = b z then ((X (a x.castSucc,a x.succ) (b x.castSucc,b x.succ) : ℤ):ℂ) else 0 := by
  let F : Pair →+ ℂ := (Matrix.entryAddMonoidHom ℂ a b).comp (pairHom (n:=k+1) (x:=x.val) (by omega)).toAddMonoidHom
  let G : Pair →+ ℂ := if ∀ z, z ≠ x.castSucc → z ≠ x.succ → a z = b z then (Int.castAddHom ℂ).comp (Matrix.entryAddMonoidHom ℤ (a x.castSucc,a x.succ) (b x.castSucc,b x.succ)) else 0
  have h : F = G := by
    refine Matrix.ext_addMonoidHom fun p q => AddMonoidHom.ext fun c => ?_
    have hs : (single p q c : Pair) = single p.1 q.1 c ⊗ₖ single p.2 q.2 1 := by rw [single_kronecker_single,mul_one]
    change pairHom (n:=k+1) (x:=x.val) (by omega) (single p q c) a b = G (single p q c)
    rw [hs,pairHom_product]
    refine (Kpz.Singlet.loc_mul_loc_apply (i:=x.castSucc) (j:=x.succ) Fin.castSucc_lt_succ.ne _ _ a b).trans ?_
    by_cases hz : ∀ z, z ≠ x.castSucc → z ≠ x.succ → a z = b z
    · simp only [G]
      rw [ite_eq_left hz,ite_eq_left hz]
      exact (Int.cast_mul _ _).symm
    · simp only [G]
      rw [ite_eq_right hz,ite_eq_right hz]
      rfl
  have hG := DFunLike.congr_fun h X
  change _ = G X at hG
  refine hG.trans ?_
  simp only [G]
  split <;> rfl

/-- Hops with given amplitudes and a function of the occupations of the sites. -/
def chainMatrix (r : ℤ) (t : Fin k → ℝ) (v : Fin (k+1) → Fin 4 → ℝ) : Obs 4 (k+1) :=
  ∑ x : Fin k, ((r:ℂ)*(t x:ℂ))•pairHom (n:=k+1) (x:=x.val) (by omega) kin+∑ y, loc y (diagonal fun p => (v y p:ℂ))

theorem chainMatrix_entry {r : ℤ} (hr : r*r = 1) (t : Fin k → ℝ) (v : Fin (k+1) → Fin 4 → ℝ) (a b : State k) :
    chainMatrix r t v a b = (gauge r a:ℂ)*((stepMatrix t v a b : ℝ):ℂ)*(gauge r b:ℂ) := by
  have h₁ (x : Fin k) : (((r:ℂ)*(t x:ℂ))•pairHom (n:=k+1) (x:=x.val) (by omega) kin) a b = (gauge r a:ℂ)*((if HopAt x a b then t x else 0 : ℝ):ℂ)*(gauge r b:ℂ) := by
    rw [Matrix.smul_apply,pairHom_entry,kin_entry,smul_eq_mul]
    by_cases h : HopAt x a b
    · rw [ite_eq_left h.1,ite_eq_left h.2,ite_eq_left h]
      have hg := congrArg (Int.cast : ℤ → ℂ) (gauge_hop hr h)
      push_cast at hg ⊢
      linear_combination (-(t x:ℂ))*hg
    · rw [ite_eq_right h,Complex.ofReal_zero,mul_zero,zero_mul]
      by_cases hz : ∀ z, z ≠ x.castSucc → z ≠ x.succ → a z = b z
      · rw [ite_eq_left hz,ite_eq_right (fun hh => h ⟨hz,hh⟩),Int.cast_zero,mul_zero]
      · rw [ite_eq_right hz,mul_zero]
  have h₂ : (∑ y, loc y (diagonal fun p => (v y p:ℂ)) : Obs 4 (k+1)) a b = (gauge r a:ℂ)*((if a = b then ∑ y, v y (a y) else 0 : ℝ):ℂ)*(gauge r b:ℂ) := by
    simp only [Matrix.sum_apply,Kpz.Experiment.loc_diagonal,diagonal_apply]
    by_cases h : a = b
    · subst h
      simp only [ite_true]
      have hg := congrArg (Int.cast : ℤ → ℂ) (gauge_sq hr a)
      push_cast at hg ⊢
      linear_combination (-(∑ y, (v y (a y):ℂ)))*hg
    · simp only [ite_eq_right h,sum_const_zero,Complex.ofReal_zero,mul_zero,zero_mul]
  rw [chainMatrix,Matrix.add_apply,Matrix.sum_apply,sum_congr rfl fun x _ => h₁ x,h₂,stepMatrix]
  push_cast
  rw [← sum_mul,← mul_sum]
  ring

/-- The powers of the energy have nonnegative entries up to the signs of the states. -/
theorem chainMatrix_pow {r : ℤ} (hr : r*r = 1) (t : Fin k → ℝ) (v : Fin (k+1) → Fin 4 → ℝ) (n : ℕ) (a b : State k) :
    (chainMatrix r t v^n) a b = (gauge r a:ℂ)*(((stepMatrix t v^n) a b : ℝ):ℂ)*(gauge r b:ℂ) := by
  have hg (a : State k) : (gauge r a:ℂ)*(gauge r a:ℂ) = 1 := by exact_mod_cast congrArg (Int.cast : ℤ → ℂ) (gauge_sq hr a)
  induction n generalizing b with
  | zero =>
    rw [pow_zero,pow_zero,Matrix.one_apply,Matrix.one_apply]
    by_cases h : a = b
    · rw [ite_eq_left h,ite_eq_left h,Complex.ofReal_one,mul_one,h,hg]
    · rw [ite_eq_right h,ite_eq_right h,Complex.ofReal_zero,mul_zero,zero_mul]
  | succ n ih =>
    rw [pow_succ,pow_succ,Matrix.mul_apply,Matrix.mul_apply]
    push_cast
    rw [mul_sum,sum_mul]
    refine sum_congr rfl fun c _ => ?_
    rw [ih,chainMatrix_entry hr]
    linear_combination ((gauge r a:ℂ)*(((stepMatrix t v^n) a c : ℝ):ℂ)*((stepMatrix t v c b : ℝ):ℂ)*(gauge r b:ℂ))*hg c

end Kpz.Hubbard
