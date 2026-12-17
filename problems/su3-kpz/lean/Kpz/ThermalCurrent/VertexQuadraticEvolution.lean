import Kpz.ThermalTransport.TrainCost
import Kpz.ThermalRegister.CurrentSymbols

/-!
# Commutators of a small Gibbs perturbation

A boundary matrix is propagated in imaginary time with the unperturbed
Hamiltonian. For small perturbations the resulting differential equation
on the unit interval preserves the scale of the first two commutators.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.ThermalCurrent

variable {α : Type} [Fintype α] [DecidableEq α]
    {N d s : ℕ} {G : LieAlg N} {V : Rep G (Fin d)} {h : ℝ}

namespace Quadratic

open Kpz.ThermalRegister

open Kpz.Lax Kpz.Setting Kpz.ThermalState Kpz.ThermalState.Block Kpz.ThermalTransport.Auxiliary
open scoped MatrixOrder ComplexOrder InnerProductSpace

variable {ρ X Y : Mat α}

variable [NeZero d] {η : Bond d} {β u : ℝ}

open Kpz.ThermalTransport Kpz.ThermalRegister.Response

namespace Endpoint

variable {I : Type} {L : I → Mat α} {ε a : ℝ}

private lemma bootstrap {f g : ℝ → Mat α}
    (hf : ∀ t, HasDerivAt f (g t) t) (hz : f 0 = 0)
    (hg : ∀ t ∈ Set.Icc (0:ℝ) 1, ‖g t‖ ≤ a + ‖f t‖ / 2)
    (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) : ‖f t‖ ≤ 2*a := by
  have h₀ : (0:ℝ) ∈ Set.Icc 0 1 := ⟨le_rfl,zero_le_one⟩
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun x => (hf x).continuousAt
  obtain ⟨z,hz',hm⟩ := isCompact_Icc.exists_isMaxOn ⟨0,h₀⟩ hc.norm.continuousOn
  have hm' (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1) : ‖f x‖ ≤ ‖f z‖ := hm hx
  have h₁ (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1) : ‖g x‖ ≤ a + ‖f z‖/2 := by
    exact (hg x hx).trans (by gcongr; exact hm' x hx)
  have hb := (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x _ => (hf x).hasDerivWithinAt) h₁ h₀ hz'
  rw [hz,sub_zero,sub_zero,Real.norm_eq_abs,abs_of_nonneg hz'.1] at hb
  have hn := (norm_nonneg _).trans (h₁ 0 h₀)
  have h₂ := hb.trans (mul_le_of_le_one_right hn hz'.2)
  linarith [hm' t ht]

private lemma derive {f : ℝ → Mat α} {x : Mat α} {t : ℝ} (hf : HasDerivAt f x t)
    (A : Mat α) : HasDerivAt (fun u => adM A (f u)) (adM A x) t := by
  exact (hf.const_mul A).sub (hf.mul_const A)

/-- A common constant for the three estimates. -/
theorem smooth_ode [Nonempty α] {f k : ℝ → Mat α} (he : 0 ≤ ε)
    (hf : ∀ t, HasDerivAt f (k t * f t) t) (hz : f 0 = 1)
    (hk : ∀ t ∈ Set.Icc (0:ℝ) 1, Smooth L ε (k t) a) (ha : a ≤ 1/2) :
    Smooth L ε (f 1 - 1) (12*a) := by
  have ha' := (hk 0 ⟨le_rfl,zero_le_one⟩).nonneg
  have h₀ (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) : ‖f t - 1‖ ≤ 2*a := by
    refine bootstrap (f:=fun u => f u - 1) (fun x => (hf x).sub_const _) (by simp [hz]) ?_ t ht
    intro x hx
    have hu := norm_le_norm_sub_add (f x) 1
    rw [norm_one] at hu
    refine (norm_mul_le ..).trans ((mul_le_mul (hk x hx).norm hu (norm_nonneg _) ha').trans ?_)
    nlinarith [norm_nonneg (f x-1)]
  have h₀' (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) : ‖f t‖ ≤ 2 := by
    have hu := norm_le_norm_sub_add (f t) 1
    rw [norm_one] at hu
    linarith [h₀ t ht]
  have h₁ (i : I) (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
      ‖adM (L i) (f t)‖ ≤ 2 * (ε*a*2) := by
    refine bootstrap (fun x => derive (hf x) (L i)) (by simp [hz,ad_apply]) ?_ t ht
    intro x hx
    rw [ad_mul]
    refine (norm_add_le ..).trans (add_le_add ((norm_mul_le ..).trans
      (mul_le_mul ((hk x hx).first i) (h₀' x hx) (norm_nonneg _) (by positivity)))
      ((norm_mul_le ..).trans ?_))
    rw [div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_right (((hk x hx).norm.trans ha).trans_eq (by ring)) (norm_nonneg _)
  have h₂ (i j : I) (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
      ‖adM (L i) (adM (L j) (f t))‖ ≤ 2 * (6*ε^2*a) := by
    refine bootstrap (fun x => derive (derive (hf x) (L j)) (L i))
      (by simp [hz,ad_apply]) ?_ t ht
    intro x hx
    rw [ad_mul,map_add,ad_mul,ad_mul,← add_assoc]
    have hb (i j : I) : ‖adM (L i) (k x) * adM (L j) (f x)‖ ≤ (ε*a)*(2*(ε*a*2)) :=
      (norm_mul_le ..).trans (mul_le_mul ((hk x hx).first i) (h₁ j x hx)
        (norm_nonneg _) (by positivity))
    refine (norm_add_le ..).trans (add_le_add ?_ ((norm_mul_le ..).trans ?_))
    · refine (norm_add_le ..).trans ((add_le_add ((norm_add_le ..).trans (add_le_add
        ((norm_mul_le ..).trans (mul_le_mul (((hk x hx).next j).first i) (h₀' x hx)
          (norm_nonneg _) (by positivity))) (hb j i))) (hb i j)).trans ?_)
      nlinarith [mul_nonneg (show 0 ≤ ε^2 * a by positivity) (sub_nonneg.mpr ha)]
    · rw [div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_right (((hk x hx).norm.trans ha).trans_eq (by ring)) (norm_nonneg _)
  have ht : (1:ℝ) ∈ Set.Icc 0 1 := ⟨zero_le_one,le_rfl⟩
  refine Smooth.of_bounds ((h₀ 1 ht).trans (by linarith)) (fun i => ?_) (fun i j => ?_)
  · simp only [map_sub, show adM (L i) 1 = 0 by simp [ad_apply], sub_zero]
    exact (h₁ i 1 ht).trans (by nlinarith [mul_nonneg he ha'])
  · simp only [map_sub, show adM (L j) 1 = 0 by simp [ad_apply], sub_zero]
    exact (h₂ i j 1 ht).trans_eq (by ring)

end Endpoint
end Quadratic
end Kpz.ThermalCurrent
