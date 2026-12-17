import Kpz.YangianEnergy.Sutherland

/-!
# Local recursion at every order

Differentiating the checked equation gives a sequence of identities
on three sites. The two offsets of the binomial convolution specify
which factor has already been differentiated.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily
open scoped Matrix.Norms.Operator

namespace Kpz.Yangian

section Operators

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {f g : ℝ → Mat ι} {n : ℕ}

/-- Product rule with a fixed offset on either factor. -/
def convolution (f g : ℝ → Mat ι) (n l r : ℕ) (u : ℝ) : Mat ι :=
  ∑ k ∈ range (n+1), (n.choose k : Mat ι) *
    iteratedDeriv (k+l) f u * iteratedDeriv (n-k+r) g u

lemma convolution_two (f g : ℝ → Mat ι) (l r : ℕ) (u : ℝ) :
    convolution f g 2 l r u =
      iteratedDeriv l f u * iteratedDeriv (2+r) g u +
      2 * iteratedDeriv (1+l) f u * iteratedDeriv (1+r) g u +
      iteratedDeriv (2+l) f u * iteratedDeriv r g u := by
  norm_num [convolution, Finset.sum_range_succ, Nat.choose]

private lemma constant_right (A : Mat ι) (hf : ContDiff ℝ n f) (u : ℝ) :
    iteratedDeriv n (fun x => f x * A) u = iteratedDeriv n f u * A := by
  rw [iteratedDeriv_fun_mul hf.contDiffAt (g := fun _ => A) contDiffAt_const,
    Finset.sum_eq_single n]
  · simp [iteratedDeriv_const]
  · intro k hk hne
    have hkn : n - k ≠ 0 := by have := mem_range.mp hk; omega
    simp [iteratedDeriv_const, hkn]
  · simp

theorem sutherland_derivatives {A B : Mat ι} (hf : ContDiff ℝ (↑(n+1 : ℕ)) f)
    (hg : ContDiff ℝ (↑(n+1 : ℕ)) g)
    (h : ∀ u : ℝ, Complex.I • (A * (f u * g u) - (f u * g u) * B) =
      deriv f u * g u - f u * deriv g u) (u : ℝ) :
    Complex.I • (A * convolution f g n 0 0 u - convolution f g n 0 0 u * B) =
      convolution f g n 1 0 u - convolution f g n 0 1 u := by
  rw [Nat.cast_add, Nat.cast_one] at hf hg
  have hf' := hf.deriv'
  have hg' := hg.deriv'
  have hfn : ContDiff ℝ n f := hf.of_le (by exact le_self_add)
  have hgn : ContDiff ℝ n g := hg.of_le (by exact le_self_add)
  have hfg : ContDiff ℝ n (fun t => f t * g t) := hfn.mul hgn
  have hp : ContDiff ℝ n (fun t => A * (f t * g t)) := contDiff_const.mul hfg
  have hq : ContDiff ℝ n (fun t => (f t * g t) * B) := hfg.mul contDiff_const
  have hs : ContDiff ℝ n (fun t => A * (f t * g t) - (f t * g t) * B) := hp.sub hq
  have h₁ : ContDiff ℝ n (fun t => deriv f t * g t) := hf'.mul hgn
  have h₂ : ContDiff ℝ n (fun t => f t * deriv g t) := hfn.mul hg'
  have hd := congrArg (fun F : ℝ → Mat ι => iteratedDeriv n F u) (funext h)
  rw [iteratedDeriv_fun_const_smul hs.contDiffAt,
    iteratedDeriv_fun_sub hp.contDiffAt hq.contDiffAt, iteratedDeriv_const_mul A hfg.contDiffAt,
    constant_right B hfg, iteratedDeriv_fun_mul hfn.contDiffAt hgn.contDiffAt,
    iteratedDeriv_fun_sub h₁.contDiffAt h₂.contDiffAt] at hd
  erw [iteratedDeriv_fun_mul hf'.contDiffAt hgn.contDiffAt,
    iteratedDeriv_fun_mul hfn.contDiffAt hg'.contDiffAt] at hd
  simpa only [convolution, Nat.add_zero, iteratedDeriv_succ'] using hd

end Operators

namespace RationalSquare

variable {N d : ℕ} {G : LieAlg N} {V : Rep G (Fin d)} [NeZero d] (Q : RationalSquare V)

theorem local_recursion (n : ℕ) (u : ℝ) :
    Complex.I • (emb12 Q.h8 * convolution Q.check23 Q.check12 n 0 0 u -
      convolution Q.check23 Q.check12 n 0 0 u * emb23 Q.h8) =
    convolution Q.check23 Q.check12 n 1 0 u - convolution Q.check23 Q.check12 n 0 1 u :=
  sutherland_derivatives (Q.checked_smooth _ _) (Q.checked_smooth _ _) Q.checked_sutherland u

end RationalSquare

end Kpz.Yangian
