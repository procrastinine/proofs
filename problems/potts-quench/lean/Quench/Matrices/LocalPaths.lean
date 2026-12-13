module

public import Quench.Matrices.LocalMark

/-!
# Separated interval measurements in a periodic trace

A row basis resolves an arbitrary function of consecutive rows
into products of coordinate projections. Two disjoint intervals
can then be read from a single periodic path.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.Heat.Local

open Potts Matrix
variable {X : Type*} [Fintype X] [DecidableEq X]
    {n j m k t a b : ℕ} {A : Matrix X X ℝ}
    {F G : (Fin j → X) → ℝ} {u : Equiv.Perm X}

def word (A : Matrix X X ℝ) (z : Fin j → X) (a : ℕ) : Fin (j+a) → Matrix X X ℝ :=
  Fin.append (fun i => projector (z i) * A) (fun _ => A)

theorem word_product (A : Matrix X X ℝ) (z : Fin j → X) (a : ℕ) :
    ringProduct (word A z a) = chain A z * A^a := by
  rw [ringProduct_add]
  simp only [word,Fin.append_left,Fin.append_right,ringProduct_const,chain]

omit [Fintype X] in
theorem pins (x y : Fin j → X) :
    (∏ i, if x i = y i then (1:ℝ) else 0) = if x=y then 1 else 0 := by
  by_cases h : x=y
  · simp [h]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  rw [ite_eq_right h]
  exact prod_eq_zero (mem_univ i) (ite_eq_right hi)

theorem word_apply (A : Matrix X X ℝ) (z : Fin j → X) (a : ℕ) (x y : Fin (j+a) → X) :
    ∏ i, word A z a i (x i) (y i) =
      (if z = (fun i : Fin j => x (i.castAdd a)) then 1 else 0) * ∏ i, A (x i) (y i) := by
  rw [Fin.prod_univ_add,Fin.prod_univ_add (fun i => A (x i) (y i))]
  simp only [word,Fin.append_left,Fin.append_right,projector,diagonal_mul,prod_mul_distrib]
  rw [pins,mul_assoc]

def segment [NeZero m] (j a : ℕ) (x : Fin m → X) :=
  fun i : Fin j => x (Fin.ofNat m (a+i.val))

theorem separated_paths [NeZero (j+a+(j+b))] (A : Matrix X X ℝ)
    (z w : Fin j → X) :
    trace (chain A z * A^a * (chain A w * A^b)) =
      ∑ x : Fin (j+a+(j+b)) → X, pathWeight A x *
        (if z=segment j 0 x then 1 else 0) * (if w=segment j (j+a) x then 1 else 0) := by
  let M := Fin.append (word A z a) (word A w b)
  have he : ringProduct M = chain A z * A^a * (chain A w * A^b) := by
    rw [ringProduct_add]
    simp only [M,Fin.append_left,Fin.append_right,word_product]
  rw [← he,ringProduct_trace (NeZero.pos _)]
  refine sum_congr rfl fun x _ => ?_
  have h₀ : (fun i : Fin j => x ((i.castAdd a).castAdd (j+b))) = segment j 0 x := by
    funext i
    rw [segment,zero_add,show i.val = ((i.castAdd a).castAdd (j+b)).val from rfl,
      Fin.ofNat_val_eq_self]
  have h₁ : (fun i : Fin j => x ((i.castAdd b).natAdd (j+a))) = segment j (j+a) x := by
    funext i
    rw [segment,show j+a+i.val = ((i.castAdd b).natAdd (j+a)).val from rfl,
      Fin.ofNat_val_eq_self]
  rw [Fin.prod_univ_add,pathWeight,Fin.prod_univ_add (fun i => A (x i) (x (finRotate _ i)))]
  simp only [M,Fin.append_left,Fin.append_right]
  rw [word_apply,word_apply,h₀,h₁]
  ring

theorem kernel_trace [NeZero (j+a+(j+b))] (A : Matrix X X ℝ) (F G : (Fin j → X) → ℝ) :
    trace (kernel A F * A^a * (kernel A G * A^b)) =
      ∑ x : Fin (j+a+(j+b)) → X, pathWeight A x *
        F (segment j 0 x) * G (segment j (j+a) x) := by
  simp only [kernel,Finset.sum_mul,Finset.mul_sum,Matrix.smul_mul,Matrix.mul_smul,
    trace_sum,trace_smul,smul_eq_mul,separated_paths,Finset.mul_sum]
  conv_lhs => arg 2; ext z; rw [sum_comm]
  rw [sum_comm]
  exact sum_congr rfl fun x _ => by simp [mul_ite];ring

theorem insert_trace [NeZero m] (A : Matrix X X ℝ) (F G : (Fin j → X) → ℝ)
    (ht : j < t) (hm : j+t < m) :
    trace (insert A F * A^(t-(j+1)) * (insert A G * A^(m-t-(j+1)))) =
      ∑ x : Fin m → X, pathWeight A x * F (segment j 0 x) * G (segment j t x) := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le ht.le
  obtain ⟨b,hb⟩ := Nat.exists_eq_add_of_le (show j+a+j ≤ m by omega)
  rw [add_assoc] at hb
  subst m
  have hh := kernel_trace (a := a) (b := b) A F G
  rw [← hh,insert,insert]
  simp only [mul_assoc]
  rw [trace_mul_comm]
  simp only [mul_assoc]
  rw [← mul_assoc (A ^ _) A,← pow_succ,← pow_succ,
    show j+a-(j+1)+1 = a by omega,
    show j+a+(j+b)-(j+a)-(j+1)+1 = b by omega]

end Quench.Heat.Local
