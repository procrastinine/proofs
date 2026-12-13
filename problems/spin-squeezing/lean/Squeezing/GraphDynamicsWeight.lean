module

public import Squeezing.GraphSpinMatching
public import Squeezing.GraphEnergy

@[expose] public section

/-!
# Real functions of the total spin deficit
-/

noncomputable section
namespace Squeezing.GraphDynamics
open ChainOperators GraphSpin GuardHilbert HybridCasimir
open scoped InnerProductSpace

variable {N l k : ℕ}


def weight (N : ℕ) (w : ℕ → ℝ) : Op N :=
  ∑ l ∈ Finset.range (N+1), (w l:ℂ) • P N l

def moment (w : ℕ → ℝ) (v : Space N) : ℝ :=
  ∑ l ∈ Finset.range (N+1), w l * ‖P N l v‖^2

def loss (N : ℕ) : Op N := weight N Nat.cast

def shifted (N : ℕ) (R : ℝ) : Op N := weight N fun l => l + R

theorem P_id (l : ℕ) (x : Space N) : P N l (P N l x) = P N l x :=
  DFunLike.congr_fun (P_idem N l) x

theorem P_diff (hne : l ≠ k) (x : Space N) : P N l (P N k x) = 0 :=
  DFunLike.congr_fun (P_mul hne) x

theorem weight_fixes (w : ℕ → ℝ) {x : Space N} (hx : P N l x = x) :
    weight N w x = (w l:ℂ) • x := by
  by_cases hl : l < N+1
  · rw [weight,sum_apply,Finset.sum_eq_single_of_mem l (Finset.mem_range.mpr hl),
      smul_apply,hx]
    intro k _ hk
    have h : P N k x = 0 := by rw [←hx,P_diff hk]
    rw [smul_apply,h,smul_zero]
  have hz : x = 0 := by rw [←hx,P_zero (by omega)]; rfl
  rw [hz,map_zero,smul_zero]

theorem weight_P (w : ℕ → ℝ) (l : ℕ) (x : Space N) :
    weight N w (P N l x) = (w l:ℂ) • P N l x := weight_fixes w (P_id l x)

theorem weight_symm (N : ℕ) (w : ℕ → ℝ) : (weight N w).toLinearMap.IsSymmetric := by
  intro x y
  change ⟪weight N w x,y⟫_ℂ = ⟪x,weight N w y⟫_ℂ
  simp only [weight,sum_apply,smul_apply,inner_sum,sum_inner,inner_smul_left,
    inner_smul_right,Complex.conj_ofReal,P_hermitian]

theorem P_weight (w : ℕ → ℝ) (l : ℕ) (x : Space N) :
    P N l (weight N w x) = (w l:ℂ) • P N l x := by
  apply ext_inner_left ℂ
  intro y
  rw [←P_hermitian,←(weight_symm N w).apply_clm,weight_P,inner_smul_left,
    Complex.conj_ofReal,inner_smul_right,P_hermitian]

theorem weight_commute (w : ℕ → ℝ) {A : Op N} (ha : Commute (casimir N) A) :
    Commute (weight N w) A := by
  apply Commute.sum_left
  intro l _
  unfold Commute SemiconjBy
  rw [GibbsSymmetry.scalar_mul,GibbsSymmetry.mul_scalar,(P_commute l ha).eq]

theorem re_smul (x y : Space N) (b : ℝ) :
    (⟪x,(b:ℂ) • y⟫_ℂ).re = b * (⟪x,y⟫_ℂ).re := by
  rw [inner_smul_right]
  simp [Complex.mul_re]

theorem re_smul_left (x y : Space N) (b : ℝ) :
    (⟪(b:ℂ) • x,y⟫_ℂ).re = b * (⟪x,y⟫_ℂ).re := by
  rw [inner_smul_left,Complex.conj_ofReal]
  simp [Complex.mul_re]

theorem form_fixes (w : ℕ → ℝ) {x : Space N} (hx : P N l x = x) :
    expval (weight N w) x = w l * ‖x‖^2 := by
  rw [expval,weight_fixes w hx,re_smul,Ward.norm_square]

theorem form_weight (w : ℕ → ℝ) (v : Space N) :
    expval (weight N w) v = moment w v := by
  rw [expval,weight,sum_apply,inner_sum,Complex.re_sum,moment]
  apply Finset.sum_congr rfl
  intro l _
  rw [smul_apply,re_smul,←Ward.norm_square,P_hermitian,P_id]

theorem resolution (v : Space N) : ∑ l ∈ Finset.range (N+1), ‖P N l v‖^2 = ‖v‖^2 := by
  have h := form_weight (fun _ => 1) v
  simpa only [weight,moment,Complex.ofReal_one,one_smul,P_sum,expval,one_apply_eq_self,
    Ward.norm_square,one_mul] using h.symm

theorem norm_weight (w : ℕ → ℝ) (v : Space N) :
    ‖weight N w v‖^2 = moment (fun l => (w l)^2) v := by
  rw [←resolution,moment]
  apply Finset.sum_congr rfl
  intro l _
  rw [P_weight,norm_smul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs]

theorem form_loss_nonneg (v : Space N) : 0 ≤ expval (loss N) v := by
  rw [loss,form_weight]
  exact Finset.sum_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg i) (sq_nonneg _)

theorem shifted_eq (N : ℕ) (R : ℝ) : shifted N R = loss N + (R:ℂ) • (1:Op N) := by
  apply ContinuousLinearMap.ext
  intro x
  simp only [shifted,loss,weight,sum_apply,add_apply,smul_apply,Complex.ofReal_add,add_smul,Finset.sum_add_distrib,
    ←Finset.smul_sum,P_expand,one_apply_eq_self]

theorem shifted_form (R : ℝ) (v : Space N) :
    expval (shifted N R) v = expval (loss N) v + R * ‖v‖^2 := by
  rw [shifted_eq,expval,add_apply,smul_apply,one_apply_eq_self,inner_add_right,
    Complex.add_re,re_smul,Ward.norm_square,expval]

theorem shifted_norm (R : ℝ) (hR : 0 ≤ R) (v : Space N) :
    ‖shifted N R v‖ ≤ ‖loss N v‖ + R * ‖v‖ := by
  rw [shifted_eq,add_apply,smul_apply,one_apply_eq_self]
  simpa only [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hR] using
    norm_add_le (loss N v) ((R:ℂ) • v)

end Squeezing.GraphDynamics
