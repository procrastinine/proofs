module

public import Squeezing.StarLimits

@[expose] public section

/-!
# Two orthogonal sectors over the binomial charge law
-/

noncomputable section
namespace Squeezing.Star
open Filter
open scoped Topology

open ChainOperators Exchange SpinBath Mixed MixedNoise PairNoise
open scoped InnerProductSpace
open Finset

/-- Two copies of the probability space of the polarized spins.
The first copy describes the symmetric sector of every group.
The second describes a normalized sum of single excitations. -/
abbrev Components (N : ℕ) := EuclideanSpace ℂ (Bool × Config N)

variable {N : ℕ}

def monomial (N : ℕ) (b : Bool) (j : ℕ) : Components N :=
  WithLp.toLp 2 (fun (c,x) => if b = c then
    (((value N x)^j / Real.sqrt (2^N) : ℝ) : ℂ) else 0)

theorem evaluate (N : ℕ) (b c : Bool) (j : ℕ) (x : Config N) :
    monomial N b j (c,x) = if b=c then
     (((value N x)^j / Real.sqrt (2^N) : ℝ) : ℂ) else 0 := rfl

theorem monomial_orthogonal {b c : Bool} (h : b ≠ c) (j k : ℕ) :
    ⟪monomial N b j,monomial N c k⟫_ℂ = 0 := by
  rw [PiLp.inner_apply]
  apply sum_eq_zero
  rintro ⟨d,x⟩ _
  by_cases hb : b=d
  · subst d
    simp [evaluate,Ne.symm h]
  simp [evaluate,hb]

theorem monomial_inner {j k l : ℕ} (h : j+k=2*l) (b : Bool) :
    ⟪monomial N b j,monomial N b k⟫_ℂ = (normalized N l:ℂ) := by
  rw [PiLp.inner_apply,Fintype.sum_prod_type,←average,sum_div,Complex.ofReal_sum]
  have hi (x : Config N) :
      ⟪(((value N x)^j / Real.sqrt (2^N) : ℝ):ℂ),
         (((value N x)^k / Real.sqrt (2^N) : ℝ):ℂ)⟫_ℂ =
         (((value N x)^(2*l)/(2:ℝ)^N:ℝ):ℂ) := by
    rw [RCLike.inner_apply,Complex.conj_ofReal,←Complex.ofReal_mul,
      mul_comm,div_mul_div_comm,←pow_add,h,←sq,Real.sq_sqrt (by positivity)]
  cases b <;> simp only [Fintype.sum_bool,evaluate,reduceCtorEq,ite_false,ite_true,
    inner_zero_left,hi,sum_const_zero,add_zero,zero_add]

def main (N i : ℕ) := monomial N false (2*i+1)
def dark (N i : ℕ) := monomial N true (2*i)

theorem main_inner (i j : ℕ) :
    ⟪main N i,main N j⟫_ℂ = (normalized N (i+j+1) : ℂ) :=
  monomial_inner (by omega) _

theorem dark_inner (i j : ℕ) :
    ⟪dark N i,dark N j⟫_ℂ = (normalized N (i+j) : ℂ) :=
  monomial_inner (by omega) _

theorem orthogonal (i j : ℕ) : ⟪main N i,dark N j⟫_ℂ = 0 :=
  monomial_orthogonal (by decide : false ≠ true) _ _

theorem unit (hN : 0 < N) : ‖main N 0‖ = 1 := by
  have h := main_inner (N:=N) 0 0
  rw [inner_self_eq_norm_sq_to_K,first hN,RCLike.ofReal_eq_complex_ofReal,
    ←Complex.ofReal_pow,Complex.ofReal_inj] at h
  nlinarith [norm_nonneg (main N 0)]

end Squeezing.Star
