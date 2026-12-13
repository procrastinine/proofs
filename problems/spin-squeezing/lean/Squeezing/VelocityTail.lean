module

public import Squeezing.VelocityDyadic

@[expose] public section

/-!
# Spectral tails and moments of the velocity

The spectral cutoff uses any complete orthonormal eigenbasis,
including an arbitrary choice within each degenerate eigenspace.
Both inequalities concern Gibbs traces of operators.
-/

noncomputable section
namespace Squeezing.Velocity
open GuardHilbert TowerIdentity ChainOperators Ward HybridGibbs Conjecture
  QuarticThermal.Distance
open scoped InnerProductSpace

variable {N k : ℕ} {H B D : Op N} {β R K C x t L : ℝ}
  {ι : Type*} [Fintype ι] {b : OrthonormalBasis ι ℂ (Space N)} {d : ι → ℝ}

def spectral (b : OrthonormalBasis ι ℂ (Space N)) (f : ι → ℝ) : Op N :=
  (b.toBasis.constr ℂ (fun i => (f i:ℂ) • b i)).toContinuousLinearMap

theorem spectral_level (b : OrthonormalBasis ι ℂ (Space N)) (f : ι → ℝ) (j : ι) :
    spectral b f (b j) = (f j:ℂ) • b j := by
  exact Module.Basis.constr_basis b.toBasis ℂ (fun i => (f i:ℂ) • b i) j

def tail (b : OrthonormalBasis ι ℂ (Space N)) (d : ι → ℝ) (t : ℝ) : Op N :=
  spectral b (fun i => if t ≤ |d i| then 1 else 0)

def absoluteMoment (b : OrthonormalBasis ι ℂ (Space N)) (d : ι → ℝ) (m : ℕ) : Op N :=
  spectral b (fun i => |d i|^m)

theorem envelope_form (hd : ∀ i, D (b i) = (d i:ℂ) • b i)
    {f : ι → ℝ} {c : ℝ} (hf : ∀ i, f i ≤ c*(Real.exp (x*d i)+Real.exp (-x*d i)))
    (v : Space N) :
    expval (spectral b f) v ≤ c*(expval (expo D (x:ℂ)) v+expval (expo D (-x:ℂ)) v) := by
  rw [diagonal_form _ b _ (spectral_level b f),
    diagonal_form _ b (fun i => Real.exp (x*d i)) (fun i => expo_level (hd i) x),
    ←Complex.ofReal_neg,diagonal_form _ b (fun i => Real.exp (-x*d i))
      (fun i => expo_level (hd i) (-x)),←Finset.sum_add_distrib,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  linarith only [mul_le_mul_of_nonneg_right (hf i) (sq_nonneg ‖inner ℂ (b i) v‖)]

theorem envelope (h : H.toLinearMap.IsSymmetric)
    (hd : ∀ i, D (b i) = (d i:ℂ) • b i) (hg : ∀ x, mgf H D β x ≤ Real.exp (L*x^2))
    {f : ι → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hf : ∀ i, f i ≤ c*(Real.exp (x*d i)+Real.exp (-x*d i))) :
    gibbs H (spectral b f) β ≤ 2*c*Real.exp (L*x^2) := by
  obtain ⟨a,E,he⟩ := eigenbasis H h
  have hm : gibbs H (spectral b f) β ≤ c*(mgf H D β x+mgf H D β (-x)) := by
    rw [mgf,mgf,Complex.ofReal_neg,gibbs_basis he,gibbs_basis he,gibbs_basis he,
      ←Finset.sum_add_distrib,Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    linarith only [mul_le_mul_of_nonneg_left (envelope_form hd hf (a j)) (law_pos E β j).le]
  have h₁ := hg (-x)
  rw [neg_sq] at h₁
  linarith only [hm,mul_le_mul_of_nonneg_left (hg x) hc,mul_le_mul_of_nonneg_left h₁ hc]

theorem projection_le {u : ℝ} (hx : 0 ≤ x) (t : ℝ) :
    (if t ≤ |u| then (1:ℝ) else 0) ≤
      Real.exp (-x*t)*(Real.exp (x*u)+Real.exp (-x*u)) := by
  split
  · rename_i ht
    have hh : 1 ≤ Real.exp (-x*t)*Real.exp (x*|u|) := by
      rw [←Real.exp_add,Real.one_le_exp_iff]
      linarith only [mul_le_mul_of_nonneg_left ht hx]
    rcases le_total 0 u with hu|hu
    · rw [abs_of_nonneg hu] at hh
      exact hh.trans (mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_right (Real.exp_pos _).le) (Real.exp_pos _).le)
    rw [abs_of_nonpos hu,mul_neg,←neg_mul] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left (Real.exp_pos _).le) (Real.exp_pos _).le)
  positivity

theorem tail_of_gaussian (h : H.toLinearMap.IsSymmetric)
    (hd : ∀ i, D (b i) = (d i:ℂ) • b i)
    (hg : ∀ x, mgf H D β x ≤ Real.exp (L*x^2)) (hl : 0 < L) (ht : 0 ≤ t) :
    gibbs H (tail b d t) β ≤ 2*Real.exp (-(t^2)/(4*L)) := by
  let x := t/(2*L)
  have hx : 0 ≤ x := by unfold x; positivity
  refine (envelope h hd hg (f:=fun i => if t ≤ |d i| then 1 else 0)
    (Real.exp_pos _).le (fun i => projection_le hx t)).trans_eq ?_
  rw [mul_assoc,←Real.exp_add]
  congr 2
  unfold x
  field_simp
  ring

theorem absolute_le (u : ℝ) (m : ℕ) :
    |u|^m ≤ (m.factorial:ℝ)*(Real.exp (1*u)+Real.exp (-1*u)) := by
  have hm : (0:ℝ) < m.factorial := by exact_mod_cast Nat.factorial_pos _
  have ht := (div_le_iff₀' hm).mp (Real.pow_div_factorial_le_exp |u| (abs_nonneg _) m)
  rw [one_mul,neg_one_mul]
  rcases le_total 0 u with hu|hu
  · rw [abs_of_nonneg hu] at ht ⊢
    exact ht.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (Real.exp_pos _).le) hm.le)
  rw [abs_of_nonpos hu] at ht ⊢
  exact ht.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (Real.exp_pos _).le) hm.le)

theorem moment_of_gaussian (h : H.toLinearMap.IsSymmetric)
    (hd : ∀ i, D (b i) = (d i:ℂ) • b i)
    (hg : ∀ x, mgf H D β x ≤ Real.exp (L*x^2)) (m : ℕ) :
    gibbs H (absoluteMoment b d m) β ≤ 2*(m.factorial:ℝ)*Real.exp L := by
  simpa only [one_pow,mul_one] using!
    envelope h hd hg (f:=fun i => |d i|^m) (Nat.cast_nonneg m.factorial)
      (fun i => absolute_le (d i) m)

theorem gaussian_tail (h : H.toLinearMap.IsSymmetric) (s : B.toLinearMap.IsSymmetric)
    (a : Expansion H k K (K*N)) (f : Fluctuation B k C R)
    (hr : 0 < R) (hβ : 0 < β)
    (hd : ∀ i, (Complex.I • comm H B) (b i) = (d i:ℂ) • b i) (ht : 0 ≤ t) :
    gibbs H (tail b d t) β ≤ 2*Real.exp (-(t^2)/(4*cost k K C β)) :=
  tail_of_gaussian h hd (gaussian h s a f hr hβ)
    (cost_pos k a.positive (f.positive hr) hβ) ht

theorem moments (h : H.toLinearMap.IsSymmetric) (s : B.toLinearMap.IsSymmetric)
    (a : Expansion H k K (K*N)) (f : Fluctuation B k C R)
    (hr : 0 < R) (hβ : 0 < β)
    (hd : ∀ i, (Complex.I • comm H B) (b i) = (d i:ℂ) • b i) (m : ℕ) :
    gibbs H (absoluteMoment b d m) β ≤ 2*(m.factorial:ℝ)*Real.exp (cost k K C β) :=
  moment_of_gaussian h hd (gaussian h s a f hr hβ) m

end Squeezing.Velocity
