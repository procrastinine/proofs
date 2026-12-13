module

public import Squeezing.VelocityPointerGate

@[expose] public section

/-!
# Moving a bounded charge predictor past a spin

The charge step is exact, so the commutator with a Lipschitz truncation
costs at most the normalized spacing times the norm of the spin.
-/

noncomputable section
namespace Squeezing.Velocity.Pointer
open ChainOperators GuardHilbert HybridGibbs GibbsSymmetry TowerIdentity Conjecture
  Ward Mixed RotationSpectrum.Radius
open scoped InnerProductSpace

open RotationSpectrum Filter
open scoped Topology

section Finite

variable {N : ℕ} {m : Magnet N} {ε k : ℝ} {A σ : Op N}

theorem capped_vector (b : m.Frame) (ε k : ℝ) {x : ℝ} {v : Space N}
    (hv : m.Q v = (x:ℂ) • v) :
    capped b ε k v = (clip k (ε*x):ℂ) • v := by
  apply b.B.repr.injective
  ext i : 1
  rw [OrthonormalBasis.repr_apply_apply,OrthonormalBasis.repr_apply_apply,
    entry_eval (capped_level b ε k),inner_smul_right]
  by_cases he : inner ℂ (b.B i) v = 0
  · rw [he,mul_zero,mul_zero]
  have hh := entry_eval b.hq v i
  rw [hv,inner_smul_right] at hh
  rw [Complex.ofReal_injective (mul_right_cancel₀ he hh)]

theorem move_charge (b : m.Frame) (ha : Charged m.Q A 1) (ε k : ℝ) :
    comm A (capped b ε k) = A * spectral b.B
      (fun i => clip k (ε*b.charge i) - clip k (ε*(b.charge i+1))) := by
  apply on_basis b.B
  intro i
  have h : m.Q (A (b.B i)) = (↑(b.charge i+1):ℂ) • A (b.B i) := by
    rw [Complex.ofReal_add]
    exact charge_step ha (b.hq i)
  rw [comm_eq,sub_apply,mul_apply_eq_comp,mul_apply_eq_comp,mul_apply_eq_comp,capped_level,
    capped_vector b ε k h,spectral_level,map_smul,map_smul,Complex.ofReal_sub,sub_smul]

theorem move_bound (b : m.Frame) (ha : Charged m.Q A 1) (he : 0 < ε) (k : ℝ) :
    ‖comm A (capped b ε k)‖ ≤ ‖A‖ * ε := by
  rw [move_charge b ha]
  refine (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left
    (spectral_norm b.B he.le ?_) (norm_nonneg _))
  intro i
  have hh := clip_lip k (show ε*b.charge i ≤ ε*(b.charge i+1) by linarith)
  rw [abs_sub_comm,abs_of_nonneg hh.1]
  linarith only [hh.2]

theorem move_prepared (b : m.Frame) (ha : Charged m.Q A 1) (hσ : 0 ≤ σ)
    (ht : basisTrace σ = 1) (he : 0 < ε) (hk : 0 ≤ k) :
    Ward.prepared σ (A*capped b ε k-capped b ε k) ≤
      k*Ward.prepared σ (A-1) + ‖A‖*ε := by
  have h : A*capped b ε k-capped b ε k = capped b ε k*(A-1) + comm A (capped b ε k) := by
    rw [comm_eq,mul_sub,mul_one]
    abel
  rw [h]
  exact (Ward.prepared_add hσ).trans (add_le_add
    ((Ward.prepared_mul hσ).trans (mul_le_mul_of_nonneg_right (capped_norm b ε hk)
      Ward.prepared_nonneg))
    ((Ward.prepared_le_norm hσ ht).trans (move_bound b ha he _)))

end Finite

variable {d : Scale} {β r : ℝ} {s : Sample d β r} {b : ∀ n, (s.m n).Frame}
  {A σ : ∀ n, Op (s.size n)} {C : ℝ}

theorem move_limit (b : ∀ n, (s.m n).Frame)
    (ha : ∀ n, Charged (s.m n).Q (A n) 1)
    (hσ : ∀ᶠ n in atTop, 0 ≤ σ n) (ht : ∀ᶠ n in atTop, basisTrace (σ n) = 1)
    (hc : ∀ᶠ n in atTop, ‖A n‖ ≤ C)
    (hl : Tendsto (fun n => Ward.prepared (σ n) (A n-1)) atTop (𝓝 0)) :
    Tendsto (fun z => Ward.prepared (σ z.2)
      (A z.2*capped (b z.2) (d.step z.2) z.1-capped (b z.2) (d.step z.2) z.1))
      successive (𝓝 0) := by
  apply fixed (F:=fun k n => Ward.prepared (σ n) (A n*capped (b n) (d.step n) k -
    capped (b n) (d.step n) k))
  filter_upwards [eventually_ge_atTop (0:ℝ)] with k hk
  have hh := (hl.const_mul k).add (d.small.const_mul C)
  rw [mul_zero,mul_zero,add_zero] at hh
  refine squeeze_zero' (Eventually.of_forall fun _ => Ward.prepared_nonneg) ?_ hh
  filter_upwards [hσ,ht,hc] with n hn htn hcn
  exact (move_prepared (b n) (ha n) hn htn (d.pos n) hk).trans
    (add_le_add_right (mul_le_mul_of_nonneg_right hcn (d.pos n).le) _)

end Squeezing.Velocity.Pointer
