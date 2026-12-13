import Kpz.Profile.WaveContactWardReduction

/-!
# Traces of covariant tensors

Tracing a commutator forces the mean to be scalar in the site
indices. Applying this identity to a product, then summing over one
free site index, determines its two possible contractions.
-/

noncomputable section

open Matrix Finset Kpz.CurrentBound

namespace Kpz.Profile.Scatter.Ward

open Recovery

variable {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ}
  {Z R : Tensor ι d} {J : ℝ}


variable {A B S : Tensor ι d}

lemma adjoint_brackets (h : Brackets S A) (hs : Sᴴ = S) : Brackets S Aᴴ := by
  intro i j k l
  have he := congrArg Matrix.conjTranspose (h j i l k)
  have ht : (S j i)ᴴ = S i j := congrArg (fun M => M i j) hs
  simp only [conjTranspose_sub,conjTranspose_mul,ht,apply_ite Matrix.conjTranspose,conjTranspose_zero] at he
  rw [← neg_sub,conjTranspose_apply,Matrix.star_eq_conjTranspose,he,neg_sub]
  simp only [conjTranspose_apply, Matrix.star_eq_conjTranspose,eq_comm]

lemma scalar_trace (h : Brackets S A) (i j : Fin d) :
    (d:ℂ)*trace (A i j) = if i=j then trace (trace A) else 0 := by
  have ht (k : Fin d) : trace (A i j) = if i=j then trace (A k k) else 0 := by
    have he := congrArg Matrix.trace (h k j i k)
    rw [trace_sub,trace_mul_comm,sub_self,ite_eq_left rfl,trace_sub,apply_ite Matrix.trace,
      trace_zero,eq_comm (a := (0:ℂ)),sub_eq_zero] at he
    exact he
  have he := sum_congr (s₁:=univ) rfl fun k _ => ht k
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at he
  have hc : trace (trace A) = ∑ i, trace (A i i) := by
    rw [show trace A = ∑ i, A i i from rfl,trace_sum]
  by_cases hi : i=j <;> simpa only [hi,ite_true,ite_false,sum_const_zero,hc] using he

lemma trace_commutes (h : Brackets S A) (i j : Fin d) :
    Commute (S i j) (trace A) := by
  apply sub_eq_zero.mp
  simp only [trace,diag_apply,Matrix.mul_sum,Matrix.sum_mul,← sum_sub_distrib]
  simp_rw [show ∀ k, S i j*A k k-A k k*S i j = _ from fun k => h i j k k]
  simp

lemma scalar_brackets (h : ∀ i j, Commute (S i j) (trace A)) :
    Brackets S (scalar (Fin d) (trace A)) := by
  intro i j k l
  have ht := (h i j).eq
  by_cases hk : k=l
  · subst l
    by_cases hi : i=k <;> by_cases hj : k=j <;>
      simp_all [scalar_apply]
  by_cases hi : i=l <;> by_cases hj : k=j <;>
    simp_all [scalar_apply]

omit [DecidableEq ι] in
private lemma trace_commutator (U V W : Matrix ι ι ℂ) :
    trace ((U*V - V*U)*W + V*(U*W - W*U)) = 0 := by
  rw [Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_assoc,Matrix.mul_assoc]
  simp only [trace_add,trace_sub]
  rw [trace_mul_comm U,Matrix.mul_assoc]
  abel

lemma indexed (h : Brackets S A) (g : Brackets S B) (i j m n : Fin d) :
    (d:ℂ)*trace (A i j * B m n) + trace (A i n * B m j) =
      (if i=j then trace (trace A * B m n) else 0) +
      (if m=j then trace ((A*B) i n) else 0) := by
  have ht (k : Fin d) : trace (A i j * B m n) +
      (if k=n then trace (A i k * B m j) else 0) =
      (if i=j then trace (A k k * B m n) else 0) +
      (if m=j then trace (A i k * B k n) else 0) := by
    have he := trace_commutator (S k j) (A i k) (B m n)
    rw [h,g,ite_eq_left rfl,Matrix.sub_mul,Matrix.mul_sub,trace_add,trace_sub,trace_sub,
      ite_mul,mul_ite,mul_ite,Matrix.zero_mul,Matrix.mul_zero,
      apply_ite Matrix.trace,apply_ite Matrix.trace,apply_ite Matrix.trace,trace_zero] at he
    linear_combination he
  have he := sum_congr (s₁:=univ) rfl fun k _ => ht k
  rw [sum_add_distrib,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    sum_ite_eq',ite_eq_left (mem_univ _)] at he
  rw [show trace A = ∑ i, A i i from rfl,Matrix.sum_mul,trace_sum,
    show (A*B) i n = ∑ k, A i k*B k n from rfl,trace_sum]
  by_cases hi : i=j <;> by_cases hg : m=j <;>
    simpa only [hi,hg,ite_true,ite_false,sum_const_zero] using he

private lemma indexed_scaled (h : Brackets S A) (g : Brackets S B) (i j m n : Fin d) :
    (d:ℂ)*((d:ℂ)*trace (A i j * B m n) + trace (A i n * B m j)) =
      (if i=j ∧ m=n then trace (trace A * trace B) else 0) +
      (if m=j ∧ i=n then trace (trace (A*B)) else 0) := by
  have he := scalar_trace ((scalar_brackets (trace_commutes h)).mul g) m n
  rw [scalar_left,trace_scalar_mul] at he
  rw [indexed h g,mul_add,mul_ite,mul_ite,he,scalar_trace (h.mul g),mul_zero]
  simp only [← ite_and]

theorem indexed_pair (h : Brackets S A) (g : Brackets S B) (i j m n : Fin d) :
    (d:ℂ)*((d:ℂ)^2-1)*trace (A i j * B m n) =
      (if m=j ∧ i=n then d*trace (trace (A*B))-trace (trace A*trace B) else 0) +
      (if i=j ∧ m=n then d*trace (trace A*trace B)-trace (trace (A*B)) else 0) := by
  have ht := indexed_scaled h g i j m n
  have hu := indexed_scaled h g i n m j
  simp only [and_comm (a:=i=n),and_comm (a:=m=n)] at hu
  have he (p : Prop) [Decidable p] (x y : ℂ) :
      (if p then d*x - y else 0) = d * (if p then x else 0) - if p then y else 0 := by
    split <;> simp
  rw [he,he]
  linear_combination (d:ℂ) * ht - hu

end Kpz.Profile.Scatter.Ward
