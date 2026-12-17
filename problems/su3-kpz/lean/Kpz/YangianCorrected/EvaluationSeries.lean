import Kpz.YangianCorrected.DoubletSwap

/-!
# Evaluation on a second fundamental spin

An unnormalized solution at auxiliary parameter v and physical
parameter u is the linear polynomial 1−(u+2P)/v. Its shifted
determinant is central. We do not need a scalar square root.
-/

noncomputable section
namespace Kpz.Yangian.Corrected
namespace Fundamental

open Axis Matrix
attribute [local instance 100] LieRing.ofAssociativeRing
variable {A : Type*} [Ring A]

variable {p : Triple A} {P : Block A} {u : A}

def eval (u : A) (p : Triple A) := fun i => u * p i

def crossing (u : A) (P : Block A) : ℕ → Block A
  | 0 => 1
  | 1 => -(scalar u + 2 * P)
  | _+2 => 0

def Central (u : A) := ∀ x : A, u*x = x*u

theorem Central.lift (hu : Central u) : Central (scalar u) := by
  intro X
  ext i j
  rw [scalar_mul,mul_scalar,hu]

theorem Exchange.first (h : Exchange p P) (u : A) :
    error p (eval u p) (crossing u P 1) 1 = 0 := by
  funext i
  have he : ⁅T (A:=A) i,scalar u⁆ = 0 := separate (fun _ => u) i i
  rw [add_correction,crossing,lie_neg,lie_add,he,two_mul,lie_add,h.cross]
  simp only [error,solved,applyPair,Pi.add_apply,plus,minus,Pi.sub_apply,Pi.zero_apply]
  noncomm_ring

theorem Exchange.second (h : Exchange p P) (hu : Central u) :
    error p (eval u p) 0 (crossing u P 1) = 0 := by
  funext i
  have ht : ⁅lift p i,P⁆ = -twist T (lift p) i := by
    have he := h.invariant i
    rw [total,Pi.add_apply,add_lie,h.cross] at he
    exact eq_neg_of_add_eq_zero_right he
  have hs : twist T (lift p) i * P + P * twist T (lift p) i = 0 := by
    have he := lie_prod (T (A:=A) i) P P
    rw [h.cross,h.square,Ring.lie_def,mul_one,one_mul,sub_self] at he
    exact he.symm
  have ha : lift (eval u p) i = scalar u * lift p i := scalar_product ..
  simp only [error,solved,applyPair,Pi.add_apply,plus,minus,Pi.sub_apply,Pi.zero_apply,ha,
    crossing]
  linear_combination (norm := (simp only [Ring.lie_def]; noncomm_ring))
    -2 * scalar u * ht - 2 * hs + scalar u * hu.lift (lift p i) -
    2 * hu.lift P * lift p i + hu.lift (twist T (lift p) i)

theorem Exchange.evaluation (h : Exchange p P) (hu : Central u) :
    Intertwiner p (eval u p) (crossing u P) := by
  refine ⟨rfl,?_,?_⟩
  · intro n i
    match n with
    | 0 => exact invariant_one p _
    | 1 =>
      rw [crossing,lie_neg,lie_add,two_mul,lie_add,h.invariant i,Ring.lie_def,
        hu.lift,sub_self,zero_add,add_zero,neg_zero]
    | _+2 => exact invariant_zero p _
  · intro n
    match n with
    | 0 => exact error_one _ _
    | 1 => exact h.first _
    | 2 => exact h.second hu
    | _+3 => exact error_zero _ _

variable [Algebra ℂ A]

theorem crossing_dual (u : A) (P : Block A) (n : ℕ) :
    dual (crossing u P) (n+1) = (-2:ℂ)^n • sharp (crossing u P 1) := by
  rw [dual,shift,Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (Nat.zero_lt_succ n))]
  · rw [Nat.choose_zero_right,Nat.cast_one,one_mul,Nat.sub_zero,sharp_smul]
  · intro i _ hi
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi
    rw [crossing,smul_zero]

theorem crossing_det (u : A) (P : Block A) (n : ℕ) :
    determinant (crossing u P) (n+1) =
      dual (crossing u P) (n+1) + crossing u P 1 * dual (crossing u P) n := by
  rw [determinant,convolution,Finset.sum_range_succ',crossing,one_mul,Nat.sub_zero,
    Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (Nat.zero_lt_succ n))]
  · rw [Nat.succ_sub_succ_eq_sub,Nat.sub_zero,add_comm]
  · intro i _ hi
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi
    rw [crossing,zero_mul]

theorem crossing_tail (u : A) (P : Block A) (n : ℕ) :
    determinant (crossing u P) (n+2) = (-2:ℂ)^n •
      ((crossing u P 1 - 2) * sharp (crossing u P 1)) := by
  rw [crossing_det,crossing_dual,crossing_dual,pow_succ,← smul_smul,mul_smul_comm,
    ← smul_add,sub_mul,neg_smul,two_smul,two_mul]
  congr 1
  abel

theorem Exchange.center (h : Exchange p P) (hu : Central u) (n : ℕ) :
    Central (determinant (crossing u P) n) := by
  have he : sharp (crossing u P 1) = -(scalar u + 2 * (1-P)) := by
    have hz : sharp P = 1-P := by rw [sharp,h.trace,scalar_one]
    rw [crossing,← zero_sub,sharp_sub,sharp_zero,sharp_add,two_mul,sharp_add,hz,sharp_scalar,
      two_mul,zero_sub]
  intro X
  match n with
  | 0 => rw [determinant_start _ rfl,one_mul,mul_one]
  | 1 =>
    rw [crossing_det,crossing_dual,pow_zero,one_smul,he,dual,shift,crossing,sharp_one,mul_one,
      crossing]
    linear_combination (norm := noncomm_ring) -2 * hu.lift X
  | k+2 =>
    have ha : (crossing u P 1 - 2) * sharp (crossing u P 1) =
        scalar u * scalar u + 4 * scalar u := by
      rw [he,crossing]
      linear_combination (norm := noncomm_ring) -4 * h.square - 2 * hu.lift P
      norm_num [two_smul]
    rw [crossing_tail,ha,smul_mul_assoc,mul_smul_comm]
    congr 1
    linear_combination (norm := noncomm_ring)
      scalar u * hu.lift X + hu.lift X * scalar u + 4 * hu.lift X

open Finset

omit [Algebra ℂ A] in
theorem central_product {M N : ℕ → A} (h : ∀ n, Central (M n)) :
    convolution M N = convolution N M := by
  funext n
  rw [convolution,convolution]
  conv_rhs => rw [← sum_range_reflect]
  refine sum_congr rfl fun i hi => ?_
  rw [Nat.add_sub_cancel,Nat.sub_sub_self (Nat.le_of_lt_succ (mem_range.mp hi)),h i]

theorem Exchange.determinant (h : Exchange p P) (hu : Central u)
    {M : ℕ → Block A} {q j : Triple A} (hm : Solution q j M)
    (ha : Passive (crossing u P) q) (hb : Passive (crossing u P) j) :
    Fundamental.determinant (convolution M (crossing u P)) =
      Fundamental.determinant (crossing u P) := by
  rw [(Passive.separate hm ha hb).flip.determinant_product,
    central_product (h.center hu),← convolution_assoc]
  change convolution (Fundamental.determinant M) _ = _
  rw [show Fundamental.determinant M = delta _ from funext hm.normalized,convolution_left]

theorem Exchange.natural (h : Exchange p P) (hu : Central u)
    {M : ℕ → Block A} {q j : Triple A} (hm : Solution q j M)
    (hq : Apart p q) (hj : Apart p j) (ha : Passive (crossing u P) q)
    (hb : Passive (crossing u P) j) {d : A}
    (hs : ∀ i, d * (p+q) i = (p+q) i * d)
    (hl : ∀ i, d * joint q j p (eval u p) i = joint p (eval u p) q j i * d) (n : ℕ) :
    scalar d * convolution M (crossing u P) n = convolution (crossing u P) M n * scalar d := by
  have x := h.evaluation hu
  have he (a : Triple A) (ht : Apart p a) : Apart (eval u p) a := by
    intro i k
    rw [Ring.lie_def,eval,mul_assoc,ht.mul,← mul_assoc,hu,mul_assoc,sub_self]
  have hp := hm.passive hq.symm hj.symm
  have hv := hm.passive (he _ hq).symm (he _ hj).symm
  have h₁ := hm.toIntertwiner.combine x hq.symm hp hv ha hb
  have h₂ := x.combine hm.toIntertwiner hq ha hb hp hv
  apply h₁.transport h₂ (by rw [add_comm q p]; exact hs) hl _ n
  intro k
  rw [h.determinant hu hm ha hb,hm.determinant_cancel (Passive.separate hm ha hb)]
  exact (h.center hu k _).symm

end Fundamental
end Kpz.Yangian.Corrected
