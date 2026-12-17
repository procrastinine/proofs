import Kpz.YangianCorrected.EvaluationSeries

/-!
# Interchange with an evaluated fundamental line

One copy of the auxiliary doublet is now a physical factor at central
parameter u. Naturality applied to the two coproduct orders will give
the rational exchange relation.
-/

noncomputable section
namespace Kpz.Yangian.Corrected
namespace Fundamental

open Axis Matrix
attribute [local instance 100] LieRing.ofAssociativeRing
variable {A : Type*} [Ring A]

open Finset
variable {B : Type*} [Ring B] [Algebra ℂ A] [Algebra ℂ B]
variable (φ : Block A →ₐ[ℂ] B) {u d : B}
variable {q j : Triple A} {M : ℕ → Block A}

omit [Algebra ℂ A] in
theorem swap_scalar (x : A) (i j : Fin 2) :
    scalar x * swap i j = swap i j * scalar x := by
  ext k l
  rw [scalar_mul,mul_scalar,swap_apply]
  split <;> simp

theorem passive_crossing (hu : Central u) (q : Triple A) :
    Passive (crossing u (φ.mapMatrix swap)) (φ ∘ lift q) := by
  intro n i
  have ht : ⁅lift (φ ∘ lift q) i,φ.mapMatrix swap⁆ = 0 := by
    ext a b
    rw [lift,scalar_comm,Ring.lie_def,AlgHom.mapMatrix_apply,Matrix.map_apply,Function.comp_apply,
      ← map_mul,← map_mul,lift,swap_scalar,sub_self,Matrix.zero_apply]
  match n with
  | 0 => rw [crossing,Ring.lie_def,mul_one,one_mul,sub_self]
  | 1 => rw [crossing,lie_neg,lie_add,two_mul,lie_add,ht,Ring.lie_def,hu.lift,sub_self,
      zero_add,zero_add,neg_zero]
  | _+2 => rw [crossing,lie_zero]

theorem mapped_apart (q : Triple A) : Apart (φ ∘ T) (φ ∘ lift q) := by
  intro i k
  simp only [Ring.lie_def,Function.comp_apply,← map_mul,(separate q).mul,sub_self]

theorem lift_coproduct (q j : Triple A) (u : B) (i : Axis) :
    joint (φ ∘ lift q) (φ ∘ lift j) (φ ∘ T) (eval u (φ ∘ T)) i = u*φ (T i) + φ (minus q j i) ∧
    joint (φ ∘ T) (eval u (φ ∘ T)) (φ ∘ lift q) (φ ∘ lift j) i = u*φ (T i) + φ (plus q j i) := by
  have ht : twist (φ ∘ T) (φ ∘ lift q) i = φ (twist T (lift q) i) := by
    cases i <;> simp only [twist,Function.comp_apply,map_mul,map_sub,map_ofNat]
  simp only [joint,Pi.add_apply,eval,Function.comp_apply,flip_twist (mapped_apart φ q).symm,
    Pi.neg_apply,ht,minus,plus,Pi.sub_apply,map_add,map_sub]
  constructor <;> abel

omit [Algebra ℂ B] in
theorem crossing_left (u : B) (P : Block B) (M : ℕ → Block B) (n : ℕ) :
    convolution (crossing u P) M (n+1) =
    M (n+1) - (scalar u + 2 * P) * M n := by
  rw [convolution,sum_range_succ',crossing,one_mul,Nat.sub_zero,sum_eq_single_of_mem 0
    (mem_range.mpr (Nat.zero_lt_succ n))]
  · rw [Nat.succ_sub_succ_eq_sub,Nat.sub_zero,crossing,neg_mul,add_comm,sub_eq_add_neg]
  · intro i _ hi
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi
    rw [crossing,zero_mul]

omit [Algebra ℂ B] in
theorem crossing_right (u : B) (P : Block B) (M : ℕ → Block B) (n : ℕ) :
    convolution M (crossing u P) (n+1) =
    M (n+1) - M n * (scalar u + 2 * P) := by
  rw [convolution,sum_range_succ,sum_range_succ,Nat.sub_self,crossing,mul_one,
    show n+1-n = 1 by omega,crossing,mul_neg,sum_eq_zero,zero_add,add_comm,sub_eq_add_neg]
  intro i hi
  rw [show n+1-i = n-1-i+2 by simp only [mem_range] at hi; omega,crossing,mul_zero]

def second (φ : Block A →ₐ[ℂ] B) (M : ℕ → Block A) :=
  φ.mapMatrix ∘ (embed (A:=A)).mapMatrix ∘ M

theorem Solution.mixed (hm : Solution q j M) (hu : Central u)
    (hs : ∀ i, d * φ (total q i) = φ (total q i) * d)
    (hl : ∀ i, d * (u*φ (T i) + φ (minus q j i)) =
      (u*φ (T i) + φ (plus q j i)) * d) (n : ℕ) :
    scalar d * (second φ M (n+1) - second φ M n * (scalar u + 2 * φ.mapMatrix swap)) =
      (second φ M (n+1) - (scalar u + 2 * φ.mapMatrix swap) * second φ M n) * scalar d := by
  have he := swap_exchange.map φ
  rw [← crossing_left,← crossing_right]
  apply he.natural hu (hm.tensor.map φ) (mapped_apart φ q) (mapped_apart φ j)
    (passive_crossing φ hu q) (passive_crossing φ hu j) _ _ (n+1)
  · intro i
    simpa only [total,Pi.add_apply,map_add,Function.comp_apply] using hs i
  · intro i
    rw [(lift_coproduct φ q j u i).1,(lift_coproduct φ q j u i).2,hl]

end Fundamental
end Kpz.Yangian.Corrected
