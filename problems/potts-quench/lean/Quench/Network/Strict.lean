module

public import Quench.Network.Discrete
public import Quench.Network.Limit

/-!
# The neutral correlation bound for the exact quantum evolution
-/

@[expose] public section
noncomputable section

open Finset

namespace Quench.FK.Network.Slab

open scoped Classical
open Potts Matrix Filter Topology

variable {J E C : Type*} {n L K m r : ℕ} {d : ℝ}

variable {P : Network J E} [Fintype J] [Fintype E] [Fintype C] [AddCommGroup C]
    [DecidableEq C] [DecidableEq J] {σ : C → ℝ} {A D : ℝ}
    {f g : (J → C) → ℝ}

theorem strict_shift (hc : P.Connected) (hq : 2 ≤ q C) (hm : 0 < m)
    (hσ : ∑ a, σ a = 0) (hi : ∀ a b, f (fun i => a i + b) = f a)
    (ha : 0 ≤ A) (hb : 0 ≤ D) (hf : ∀ a, |f a| ≤ A) (hg : ∀ a, |g a| ≤ D) :
    spinVariance σ * |cov (P.heat C P.shift m) f g| ≤
      (2 + 2 * (Fintype.card J : ℝ) * Fintype.card J) * A * D * (1-reset P C)^m *
        mean (P.heat C P.shift m) (magnetization σ) (magnetization σ) := by
  have hh := kernel_limit P C m
  have hz := (norm_pos P C P.shift (Nat.cast_nonneg m)).ne'
  have ha' := ((cov_limit hh hz f g).abs).const_mul (spinVariance σ)
  have hb' := (((reset_limit P C).const_sub 1).pow m).const_mul
    ((2 + 2 * (Fintype.card J : ℝ) * Fintype.card J) * A * D)
  refine le_of_tendsto_of_tendsto ha' (hb'.mul
    (mean_limit hh hz (magnetization σ) (magnetization σ))) ?_
  filter_upwards [eventually_gt_atTop 0] with K hK
  exact discrete hc hq (by positivity) hK hm hσ hi ha hb hf hg

/-- One invariant observable suffices. In addition to the magnetic decay,
the bound contains the probability cost of keeping separate components
across every unit time interval. -/
theorem strict (hc : P.Connected) (hq : 2 ≤ q C) (e : ℝ) (hm : 0 < m)
    (hσ : ∑ a, σ a = 0) (hi : ∀ a b, f (fun i => a i + b) = f a)
    (ha : 0 ≤ A) (hb : 0 ≤ D) (hf : ∀ a, |f a| ≤ A) (hg : ∀ a, |g a| ≤ D) :
    spinVariance σ * |cov (P.heat C e m) f g| ≤
      (2 + 2 * (Fintype.card J : ℝ) * Fintype.card J) * A * D * (1-reset P C)^m *
        mean (P.heat C e m) (magnetization σ) (magnetization σ) := by
  have h := strict_shift hc hq hm hσ hi ha hb hf hg
  rw [heat_eq,cov_smul (Real.exp_pos _).ne',mean_smul (Real.exp_pos _).ne'] at h ⊢
  exact h

end Quench.FK.Network.Slab
end
