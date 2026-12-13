module

public import Squeezing.DiffuseForces
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Analysis.Calculus.Deriv.Prod

@[expose] public section

/-!
# An exponential bound for a sum of operator norms
-/

noncomputable section
namespace Squeezing.DiffuseSpin
open Filter ChainOperators Exchange Mixed
open scoped Topology InnerProductSpace

variable {N : ℕ} {p : ℝ}

open GraphEnergy SpinTraces HybridCasimir OAT TowerIdentity Velocity GuardHilbert Conjecture
open Ward hiding ad
variable {H A : Op N} {k : ℕ} {J R t : ℝ}

theorem lp_deriv {ι : Type*} [Fintype ι] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {q : ENNReal} [Fact (1 ≤ q)] {f : ℝ → ι → E} {g : ι → E}
    (h : ∀ i, HasDerivAt (fun s => f s i) (g i) t) :
    HasDerivAt (fun s => (WithLp.toLp q (f s) : PiLp q (fun _ : ι => E)))
      (WithLp.toLp q g) t := by
  have hp : HasDerivAt f g t := (hasDerivAt_pi (φ:=f) (φ':=g) (x:=t)).2 h
  exact (PiLp.continuousLinearEquiv q ℝ (fun _ : ι => E)).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hp

theorem norm_growth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : ℝ → E} {C : ℝ} (hf : ∀ x, HasDerivAt f (g x) x)
    (hb : ∀ x, ‖g x‖ ≤ C * ‖f x‖) (t : ℝ) :
    ‖f t‖ ≤ ‖f 0‖ * Real.exp (C*|t|) := by
  have ht {u : ℝ} (hu : 0 ≤ u) (f g : ℝ → E) (hd : ∀ x, HasDerivAt f (g x) x)
      (he : ∀ x, ‖g x‖ ≤ C * ‖f x‖) : ‖f u‖ ≤ ‖f 0‖ * Real.exp (C*u) := by
    have h := norm_le_gronwallBound_of_norm_deriv_right_le (K:=C) (ε:=0)
      (a:=0) (b:=u) (f:=f) (f':=g)
      ((continuous_iff_continuousAt.mpr (fun x => (hd x).continuousAt)).continuousOn)
      (fun x _ => (hd x).hasDerivWithinAt) le_rfl
      (fun x _ => by rw [add_zero];exact he x) u ⟨hu,le_rfl⟩
    rwa [sub_zero,gronwallBound_ε0] at h
  rcases le_total 0 t with h | h
  · rw [abs_of_nonneg h]
    exact ht h f g hf hb
  have hm (x : ℝ) : HasDerivAt (fun y => f (0-y)) (-(g (0-x))) x :=
    (hf _).comp_const_sub 0 x
  have he := ht (neg_nonneg.mpr h) _ _ hm (fun x => by rw [norm_neg];exact hb _)
  rw [abs_of_nonpos h]
  simpa using he

theorem sum_growth {ι : Type*} [Fintype ι] {f g : ℝ → ι → Op N} {C : ℝ}
    (hf : ∀ x i, HasDerivAt (fun s => f s i) (g x i) x)
    (hb : ∀ x, ∑ i, ‖g x i‖ ≤ C * ∑ i, ‖f x i‖) (t : ℝ) :
    ∑ i, ‖f t i‖ ≤ (∑ i, ‖f 0 i‖) * Real.exp (C*|t|) := by
  have h := norm_growth (fun x => lp_deriv (q:=1) (f:=f) (g:=g x) (hf x))
    (C:=C) (fun x => by rw [PiLp.norm_eq_of_L1,PiLp.norm_eq_of_L1];exact hb x) t
  rw [PiLp.norm_eq_of_L1,PiLp.norm_eq_of_L1] at h
  exact h

end Squeezing.DiffuseSpin
