module

public import Kpz.Profile.WavePainleveCode

/-!
# Checking the value and two derivatives on a polynomial piece

The same integer recursion evaluates the data at the two junctions
and at the large integer used to form the differential equation.
-/

@[expose] public section

namespace Kpz.Profile.Painleve

open Polynomial

/-- The value, first derivative and second derivative in local coordinates. -/
structure Jet where
  val : ℤ
  vel : ℤ
  acc : ℤ
deriving DecidableEq

def jet (x : ℤ) : List ℤ → Jet
  | [] => ⟨0,0,0⟩
  | a::p =>
    let j := jet x p
    ⟨a+x*j.val,j.val+x*j.vel,2*j.vel+x*j.acc⟩

def mass : List ℤ → ℕ
  | [] => 0
  | a::p => a.natAbs + mass p

lemma jet_eval (x : ℤ) (u : List ℤ) :
    let p := ofCoeffList u
    jet x u = ⟨p.eval x,(derivative p).eval x,(derivative (derivative p)).eval x⟩ := by
  induction u with
  | nil => simp [jet]
  | cons a u ih =>
    simp only [jet, ih, ofCoeffList_cons, derivative_add, derivative_C, derivative_mul,
      derivative_X, one_mul, zero_add,eval_add,eval_mul,eval_X,eval_C]
    congr 1
    ring

lemma mass_coeff (u : List ℤ) (j : ℕ) :
    |(ofCoeffList u).coeff j| ≤ (mass u:ℤ) := by
  induction u generalizing j with
  | nil => simp [mass]
  | cons a u ih =>
    cases j with
    | zero =>
      simp [mass,ofCoeffList_cons]
    | succ j =>
      simp only [mass,ofCoeffList_cons,coeff_add,coeff_C, Nat.succ_ne_zero,
        ite_false,zero_add,coeff_X_mul, Nat.cast_add]
      exact (ih j).trans (le_add_of_nonneg_left (Nat.cast_nonneg _))

lemma mass_degree (u : List ℤ) : (ofCoeffList u).natDegree ≤ u.length := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro i hi
  rw [coeff_ofCoeffList]
  simp [List.getD, List.getElem?_eq_none (le_of_lt hi)]

lemma mass_eval (u : List ℤ) {x : ℝ} (hx : |x| ≤ 1) :
    |aeval x (ofCoeffList u)| ≤ (mass u:ℝ) := by
  induction u with
  | nil => simp [mass]
  | cons a u ih =>
    rw [ofCoeffList_cons,map_add,map_mul,aeval_C,aeval_X,mass,Nat.cast_add]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · simp [← Int.cast_abs]
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hx).trans ih

def head (u : List ℤ) := u.headD 0

lemma mass_interval (u : List ℤ) {x : ℝ} (hx : |x| ≤ 1) :
    |aeval x (ofCoeffList u) - ↑(head u)| ≤ (mass u.tail:ℝ) := by
  cases u with
  | nil => simp [mass,head]
  | cons a u =>
    rw [ofCoeffList_cons,map_add,map_mul,aeval_C,aeval_X]
    simp only [head,List.headD_cons,List.tail_cons,algebraMap_int_eq, Int.coe_castRingHom,
      add_sub_cancel_left,abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hx).trans (mass_eval _ hx)

namespace Code

def series (b : ℕ) (u : List ℤ) : Code :=
  ⟨u.length,mass u,(jet ↑(2^b:ℕ) u).val⟩

def diff (c : Code) (v : ℤ) : Code := ⟨c.degree, c.bound*c.degree, v⟩

def first (b : ℕ) (u : List ℤ) : Code :=
  (series b u).diff (jet ↑(2^b:ℕ) u).vel

def second (b : ℕ) (u : List ℤ) : Code :=
  (first b u).diff (jet ↑(2^b:ℕ) u).acc

lemma represents (b : ℕ) (u : List ℤ) : Represents b (series b u) (ofCoeffList u) :=
  ⟨mass_degree _, mass_coeff _, by simp [series,jet_eval]⟩

lemma Represents.diff {b : ℕ} {c : Code} {p : ℤ[X]} {z : ℤ}
    (hc : Represents b c p) (he : (derivative p).eval ↑(2^b:ℕ) = z) :
    Represents b (c.diff z) (derivative p) := by
  refine ⟨(natDegree_derivative_le _).trans (le_trans (Nat.sub_le _ _) hc.deg),?_,he⟩
  intro i
  rw [coeff_derivative]
  by_cases hi : i+1 ≤ c.degree
  · have hp : 0 ≤ (i:ℤ)+1 := by positivity
    rw [abs_mul, abs_of_nonneg hp,Code.diff,Nat.cast_mul]
    exact mul_le_mul (hc.coeff _) (by exact_mod_cast hi) hp (Nat.cast_nonneg _)
  rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hc.deg (not_le.mp hi)),
    zero_mul, abs_zero]
  exact Nat.cast_nonneg _

lemma represents_first (b : ℕ) (u : List ℤ) :
    Represents b (first b u) (derivative (ofCoeffList u)) :=
  (represents b u).diff (by simp [jet_eval])

lemma represents_second (b : ℕ) (u : List ℤ) :
    Represents b (second b u) (derivative (derivative (ofCoeffList u))) :=
  (represents_first b u).diff (by simp [jet_eval])

end Code

end Kpz.Profile.Painleve
