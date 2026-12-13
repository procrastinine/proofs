module

public import Quench.Protocol.Entropy

/-!
# Entropy of a dominated component

If a state dominates a fraction p of a second state, test the
quadratic form inequality on the inverse applied to each eigenvector
of the second state. The inverse is set to zero on the kernel. The
scalar logarithm inequality then bounds the relative entropy by
negative log p, including for singular states.
-/

@[expose] public section
noncomputable section

open Filter Set Topology Complex

namespace Quench.Protocol

open scoped InnerProductSpace

namespace State

variable {J H : Type*} [Fintype J] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (σ : State J H)

def inverseApply (x : H) : H :=
  σ.basis.repr.symm (WithLp.toLp 2 fun k => ((σ.weight k)⁻¹ : ℝ) • ⟪σ.basis k,x⟫_ℂ)

def inverseMean (x : H) := ∑ k, (σ.weight k)⁻¹ * ‖⟪σ.basis k,x⟫_ℂ‖^2

theorem inverse_component (x : H) (k : J) :
    ⟪σ.basis k,σ.inverseApply x⟫_ℂ =
      (((σ.weight k)⁻¹ : ℝ) : ℂ) * ⟪σ.basis k,x⟫_ℂ := by
  rw [← σ.basis.repr_apply_apply,inverseApply,LinearIsometryEquiv.apply_symm_apply]
  exact Complex.real_smul

theorem inverse_inner (x : H) : ⟪x,σ.inverseApply x⟫_ℂ = (σ.inverseMean x : ℂ) := by
  rw [← σ.basis.sum_inner_mul_inner x,inverseMean,ofReal_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [σ.inverse_component,mul_left_comm,← inner_conj_symm (𝕜 := ℂ) x (σ.basis k),
    Complex.conj_mul',ofReal_mul,ofReal_pow]

theorem inverse_diagonal (x : H) :
    σ.diagonal (σ.inverseApply x) = σ.inverseMean x := by
  apply Finset.sum_congr rfl
  intro k _
  rw [norm_inner_symm,σ.inverse_component,norm_mul,Complex.norm_of_nonneg
    (inv_nonneg.mpr (σ.nonnegative _)),mul_pow,← mul_assoc]
  by_cases hk : σ.weight k = 0
  · simp [hk]
  rw [sq ((σ.weight k)⁻¹),mul_inv_cancel_left₀ hk]

variable {σ} {ρ : State J H} {p : ℝ}

theorem Dominates.inverse_bound (h : σ.Dominates ρ p) (hp : 0 < p) (j : J) :
    p * ρ.weight j * σ.inverseMean (ρ.basis j) ≤ 1 := by
  have ht := (mul_le_mul_of_nonneg_left
    (ρ.weight_component (σ.inverseApply (ρ.basis j)) j) hp.le).trans (h _)
  rw [norm_inner_symm,σ.inverse_inner,norm_real,Real.norm_eq_abs,sq_abs,σ.inverse_diagonal] at ht
  have hh : 0 ≤ σ.inverseMean (ρ.basis j) := by
    rw [← σ.inverse_diagonal]
    exact σ.diagonal_nonneg _
  rcases hh.eq_or_lt with h0|h0
  · simp [← h0]
  apply (mul_le_mul_iff_left₀ h0).mp
  linarith

theorem Dominates.log_bound (h : σ.Dominates ρ p) (hp : 0 < p)
    {j : J} (hj : 0 < ρ.weight j) :
    (∑ k, ρ.transition σ j k * (Real.log (ρ.weight j) - Real.log (σ.weight k))) ≤
      -Real.log p := by
  have hs := h.supported hp
  have he (k : J) : ρ.transition σ j k * (Real.log (ρ.weight j) - Real.log (σ.weight k)) ≤
      p * ρ.weight j * ((σ.weight k)⁻¹ * ρ.transition σ j k) -
        (1 + Real.log p) * ρ.transition σ j k := by
    rcases (σ.nonnegative k).eq_or_lt with hk|hk
    · simp [hs j k hj hk.symm]
    have hl := Real.log_le_sub_one_of_pos (div_pos (mul_pos hp hj) hk)
    rw [Real.log_div (mul_pos hp hj).ne' hk.ne',Real.log_mul hp.ne' hj.ne',div_eq_mul_inv] at hl
    linarith [mul_le_mul_of_nonneg_right hl (ρ.transition_nonnegative σ j k)]
  apply (Finset.sum_le_sum (s := Finset.univ) fun k _ => he k).trans
  rw [Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.mul_sum,ρ.row_sum σ]
  have ht := h.inverse_bound hp j
  unfold inverseMean at ht
  unfold transition
  linarith

theorem Dominates.relative_le (h : σ.Dominates ρ p) (hp : 0 < p) :
    ρ.relative σ ≤ -Real.log p := by
  rw [ρ.relative_expand]
  calc
    _ ≤ ∑ j, ρ.weight j * (-Real.log p) := by
      apply Finset.sum_le_sum
      intro j _
      rcases (ρ.nonnegative j).eq_or_lt with hj|hj
      · simp [← hj]
      simp only [mul_assoc,← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (h.log_bound hp hj) hj.le
    _ = _ := by rw [← Finset.sum_mul,ρ.mass,one_mul]

end State

end Quench.Protocol
end
