module

public import Squeezing.HomogeneousTransfer

@[expose] public section

/-!
# Uniform stability of collective moments

For unit vectors at distance at most $\delta$, every collective spin
component changes by at most $N\delta$. We use a lower bound $N/4$
on the mean in the preparation direction to keep the denominator of
the readout separated from zero.
-/

noncomputable section
namespace Squeezing.Homogeneous.Stability

open ChainOperators Conjecture Mixed GuardHilbert Direction
open scoped InnerProductSpace

variable {N : ℕ} {ψ φ : Space N} {A B : Op N} {δ : ℝ} {v : Direction.Vector}

def weight (ψ : Space N) := square (signal (Mixed.projector ψ))

structure Bright (ψ : Space N) : Prop where
  size : 0 < (N:ℝ)
  unit : ‖ψ‖ = 1
  mean : (N:ℝ)/4 ≤ expval (jx N) ψ

theorem moment (ψ : Space N) (A : Op N) :
    mean (Mixed.projector ψ) A = expval A ψ := by
  rw [mean,projector_trace]
  rfl

theorem combination (ψ : Space N) (v : Direction.Vector) :
    expval (observable N v) ψ = pairing v (signal (Mixed.projector ψ)) := by
  rw [observable,HybridCasimir.transverse_split]
  simp only [signal,pairing,moment,expval,jy,add_apply,smul_apply,inner_add_right,
    inner_smul_right,Complex.add_re,Complex.re_ofReal_mul]
  ring

theorem weight_eq (ψ : Space N) : weight ψ = expval (jx N) ψ^2 + expval (jy N) ψ^2 +
    expval (jz N) ψ^2 := by simp only [weight,square_eq,signal,moment]

theorem norm_y (N : ℕ) : ‖jy N‖ ≤ (N:ℝ)/2 := transverse_norm N 1 0 (by norm_num)

theorem norm_z (N : ℕ) : ‖jz N‖ ≤ (N:ℝ)/2 := by
  rw [←PathQuench.transverse_z]
  exact transverse_norm N 0 1 (by norm_num)

theorem component (h : ‖ψ‖ = 1) (ha : ‖A‖ ≤ (N:ℝ)/2) :
    |expval A ψ| ≤ (N:ℝ)/2 := (abs_expval_le A ψ h).trans ha

theorem component_sq (h : ‖ψ‖ = 1) (ha : ‖A‖ ≤ (N:ℝ)/2) :
    expval A ψ^2 ≤ (N:ℝ)^2/4 := by
  rw [←sq_abs]
  exact (pow_le_pow_left₀ (abs_nonneg _) (component h ha) 2).trans_eq (by ring)

theorem change (h : ‖ψ‖ = 1) (k : ‖φ‖ = 1) (hd : ‖ψ-φ‖ ≤ δ) (ha : ‖A‖ ≤ (N:ℝ)/2) :
    |expval A ψ - expval A φ| ≤ δ*N := by
  apply (expval_stability A φ ψ k h).trans
  calc
    _ ≤ 2*((N:ℝ)/2)*δ := by gcongr
    _ = δ*N := by ring

theorem change_sq (h : ‖ψ‖ = 1) (k : ‖φ‖ = 1) (hd : ‖ψ-φ‖ ≤ δ) (ha : ‖A‖ ≤ (N:ℝ)/2) :
    |expval A ψ^2 - expval A φ^2| ≤ δ*N^2 := by
  have he : |expval A ψ+expval A φ| ≤ N :=
    (abs_add_le _ _).trans (by linarith only [component h ha,component k ha])
  rw [sq_sub_sq,abs_mul,mul_comm |expval A ψ+expval A φ|]
  exact (mul_le_mul (change h k hd ha) he (abs_nonneg _) ((abs_nonneg _).trans
    (change h k hd ha))).trans_eq (by ring)

namespace Bright

theorem x_pos (h : Bright ψ) : 0 < expval (jx N) ψ := (div_pos h.size (by norm_num)).trans_le h.mean

theorem lower (h : Bright ψ) : (N:ℝ)^2/16 ≤ weight ψ := by
  rw [weight_eq]
  have hp := pow_le_pow_left₀ (by positivity) h.mean 2
  linarith only [hp,sq_nonneg (expval (jy N) ψ),sq_nonneg (expval (jz N) ψ)]

theorem pos (h : Bright ψ) : 0 < weight ψ :=
  (div_pos (sq_pos_of_pos h.size) (by norm_num)).trans_le h.lower

theorem upper (h : Bright ψ) : weight ψ ≤ (N:ℝ)^2 := by
  rw [weight_eq]
  linarith only [component_sq h.unit (jx_norm N),component_sq h.unit (norm_y N),
    component_sq h.unit (norm_z N),sq_nonneg (N:ℝ)]

theorem distance (h : Bright ψ) (k : Bright φ) (hd : ‖ψ-φ‖ ≤ δ) :
    |weight ψ-weight φ| ≤ 3*δ*N^2 := by
  rw [weight_eq,weight_eq,add_sub_add_comm,add_sub_add_comm]
  exact (abs_add_le _ _).trans ((add_le_add
    ((abs_add_le _ _).trans (add_le_add (change_sq h.unit k.unit hd (jx_norm N))
      (change_sq h.unit k.unit hd (norm_y N))))
    (change_sq h.unit k.unit hd (norm_z N))).trans_eq (by ring))

end Bright

theorem coordinates (hv : v ∈ sphere) : |v.1| ≤ 1 ∧ |v.2.1| ≤ 1 ∧ |v.2.2| ≤ 1 := by
  change square v = 1 at hv
  rw [square_eq] at hv
  refine ⟨?_,?_,?_⟩ <;> rw [←sq_le_sq₀ (abs_nonneg _) zero_le_one,sq_abs] <;>
    linarith only [hv,sq_nonneg v.1,sq_nonneg v.2.1,sq_nonneg v.2.2]

theorem norm_component {a : ℝ} (h : |a| ≤ 1) (ha : ‖A‖ ≤ (N:ℝ)/2) :
    ‖(a:ℂ) • A‖ ≤ (N:ℝ)/2 := by
  rw [norm_smul,Complex.norm_real,Real.norm_eq_abs]
  exact (mul_le_of_le_one_left (norm_nonneg _) h).trans ha

theorem norm_observable (N : ℕ) (hv : v ∈ sphere) : ‖observable N v‖ ≤ 3*N/2 := by
  obtain ⟨h₁,h₂,h₃⟩ := coordinates hv
  rw [observable,HybridCasimir.transverse_split]
  exact (norm_add_le _ _).trans ((add_le_add (norm_component h₁ (jx_norm N))
    ((norm_add_le _ _).trans (add_le_add (norm_component h₂ (norm_y N))
      (norm_component h₃ (norm_z N))))).trans_eq (by ring))

theorem norm_sq_difference (A B : Op N) :
    ‖A^2-B^2‖ ≤ (‖A‖+‖B‖)*‖A-B‖ := by
  rw [show A^2-B^2 = A*(A-B)+(A-B)*B by rw [sq,sq,mul_sub,sub_mul]; abel,add_mul,
    mul_comm ‖B‖]
  exact (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))

theorem second_change (h : ‖ψ‖ = 1) (k : ‖φ‖ = 1) (hd : ‖ψ-φ‖ ≤ δ)
    (ha : ‖A‖ ≤ 3*N/2) (hb : ‖B‖ ≤ 2*N) (he : ‖A-B‖ ≤ 6*δ*N) :
    |expval (A^2) ψ-expval (B^2) φ| ≤ 26*δ*N^2 := by
  have hp : 0 ≤ δ := (norm_nonneg _).trans hd
  have hx := expval_stability (A^2) φ ψ k h
  have hy : |expval (A^2) φ - expval (B^2) φ| ≤ ‖A^2-B^2‖ := by
    have he (C D : Op N) : expval (C-D) φ = expval C φ-expval D φ := by
      change (⟪φ,C φ-D φ⟫_ℂ).re = _
      rw [inner_sub_right,Complex.sub_re]
      rfl
    exact (congrArg abs (he (A^2) (B^2))).symm.le.trans (abs_expval_le _ _ k)
  apply (abs_sub_le _ (expval (A^2) φ) _).trans
  refine (add_le_add hx (hy.trans (norm_sq_difference _ _))).trans ?_
  calc
    _ ≤ 2*(3*(N:ℝ)/2)^2*δ + (3*N/2+2*N)*(6*δ*N) := by
      have hs := (norm_pow_le A 2).trans (pow_le_pow_left₀ (norm_nonneg _) ha 2)
      gcongr
    _ ≤ _ := by linarith only [show 0 ≤ δ*(N:ℝ)^2 by positivity]

end Squeezing.Homogeneous.Stability
