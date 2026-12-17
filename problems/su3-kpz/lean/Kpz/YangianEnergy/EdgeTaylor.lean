import Kpz.YangianEnergy.EdgePhase
import Kpz.ThermalHierarchy.Gram

/-!
# Taylor coefficients for positive mixtures of Lorentzians

A first-order resolvent makes it possible to compute every
derivative at zero without interchanging limits and integrals.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily
open scoped Kronecker

namespace Kpz.Yangian

variable {N d : ℕ} {G : LieAlg N} {V : Rep G (Fin d)}

open Kpz.ThermalHierarchy

namespace SpinTrace

def pole (r u : ℝ) : ℂ := (1 - (r:ℂ)*Complex.I*u)⁻¹

lemma real_pole (r u : ℝ) : ((pole r u).re : ℂ) = peak r u := by
  unfold pole peak
  congr 1
  rw [Complex.inv_re, Complex.normSq_apply]
  simp
  ring_nf

lemma pole_derivative (r u : ℝ) : HasDerivAt (pole r) ((r:ℂ)*Complex.I*(pole r u)^2) u := by
  have e : (1 - (r:ℂ)*Complex.I*u) ≠ 0 := by
    intro h
    have h' := congrArg Complex.re h
    simp at h'
  have h : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 u := by
    simpa using ((hasDerivAt_id u).ofReal_comp)
  apply (((h.const_mul ((r:ℂ)*Complex.I)).const_sub 1).inv e).congr_deriv
  unfold pole
  simp [inv_pow, div_eq_mul_inv]

def poleTerm (r : ℝ) (n : ℕ) (u : ℝ) : ℂ :=
  (n.factorial : ℂ) * Gram.phase r n * (pole r u)^(n+1)

lemma poleTerm_deriv (r : ℝ) (n : ℕ) (u : ℝ) :
    HasDerivAt (poleTerm r n) (poleTerm r (n+1) u) u := by
  apply (((pole_derivative r u).pow (n+1)).const_mul
    ((n.factorial:ℂ)*Gram.phase r n)).congr_deriv
  rw [poleTerm, Nat.factorial_succ, Nat.cast_mul, Gram.phase, Gram.phase, pow_succ,
    Nat.add_sub_cancel, pow_succ _ (n+1), pow_succ _ n]
  ring

def peakTerm (r : ℝ) (n : ℕ) (u : ℝ) : ℂ := (poleTerm r n u).re

lemma peakTerm_deriv (r : ℝ) (n : ℕ) (u : ℝ) :
    HasDerivAt (peakTerm r n) (peakTerm r (n+1) u) u :=
  (Complex.ofRealCLM.comp Complex.reCLM).hasFDerivAt.comp_hasDerivAt u (poleTerm_deriv r n u)

lemma peakTerm_init (r u : ℝ) : peakTerm r 0 u = peak r u := by
  simp [peakTerm,poleTerm,Gram.phase,real_pole]

lemma peakTerm_zero (r : ℝ) (n : ℕ) :
    peakTerm r n 0 = (n.factorial:ℂ) * (Gram.phase r n).re := by
  simp [peakTerm,poleTerm,pole]

lemma peak_mixture {J : Type*} [Fintype J] (w : J → ℂ) (r : J → ℝ) (n : ℕ) :
    iteratedDeriv n (fun u => ∑ j, w j * peak (r j) u) 0 =
      (n.factorial:ℂ) * ∑ j, w j * (Gram.phase (r j) n).re := by
  let F (n : ℕ) (u : ℝ) := ∑ j, w j * peakTerm (r j) n u
  have hd (n) : deriv (F n) = F (n+1) := by
    funext u
    exact (HasDerivAt.fun_sum (u := Finset.univ)
      (A := fun j u => w j * peakTerm (r j) n u)
      (A' := fun j => w j * peakTerm (r j) (n+1) u)
      (fun j _ => (peakTerm_deriv (r j) n u).const_mul _)).deriv
  have he (n) : iteratedDeriv n (fun u => ∑ j, w j * peak (r j) u) = F n := by
    induction n with
    | zero => simp [F,peakTerm_init]
    | succ n ih => rw [iteratedDeriv_succ, ih, hd]
  rw [he, Finset.mul_sum]
  unfold F
  exact Finset.sum_congr rfl fun j _ => by rw [peakTerm_zero, mul_left_comm]

end SpinTrace
end Kpz.Yangian
