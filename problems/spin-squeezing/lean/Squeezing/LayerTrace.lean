module

public import Squeezing.LayerMagnet

@[expose] public section

/-!
# Trace norm on the measured spins

The charge probabilities give the actual reduced Gibbs density by
duality against every measured operator. For differences diagonal in
the common basis, the trace norm equals the sum of the absolute
differences of the probabilities. The maximizing observable is the
diagonal sign of that difference.
-/

noncomputable section
namespace Squeezing.Layer.Thermal

open ChainOperators Exchange HybridGibbs GuardHilbert Conjecture Filter
open scoped InnerProductSpace Topology

variable {n N : ℕ} {κ α β J m : ℝ}

/-- Trace norm in its dual formulation. -/
def traceNorm (ρ : Op N) :=
  sSup {t : ℝ | ∃ A : Op N, ‖A‖ ≤ 1 ∧ t = ‖basisTrace (ρ*A)‖}

def matrix (f : Index n → ℝ) : Op (2*n) :=
  ∑ i, (f i:ℂ) • Mixed.projector ((levels n).B i)

theorem matrix_trace (f : Index n → ℝ) (A : Op (2*n)) :
    basisTrace (matrix f*A) =
      ∑ i, (f i:ℂ)*⟪(levels n).B i,A ((levels n).B i)⟫_ℂ := by
  rw [matrix,Finset.sum_mul,trace_eq,ContinuousLinearMap.toLinearMap_sum,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [←Mixed.projector_trace,trace_eq]
  exact map_smul (LinearMap.trace ℂ (Space (2*n))) (f i:ℂ)
    (Mixed.projector ((levels n).B i)*A).toLinearMap

theorem matrix_mean (f : Index n → ℝ) (A : Op (2*n)) :
    Mixed.mean (matrix f) A = ∑ i, f i*expval A ((levels n).B i) := by
  simp only [Mixed.mean,matrix_trace,Complex.re_sum,Complex.re_ofReal_mul,expval]

theorem matrix_sub (f g : Index n → ℝ) :
    matrix f - matrix g = matrix (fun i => f i - g i) := by
  rw [matrix,matrix,matrix,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [Complex.ofReal_sub]
  exact (sub_smul (f i:ℂ) (g i:ℂ) _).symm

theorem matrix_eigen (f : Index n → ℝ) (i : Index n) :
    matrix f ((levels n).B i) = (f i:ℂ) • (levels n).B i := by
  rw [matrix,sum_apply,Finset.sum_eq_single i]
  · simp [smul_apply,Mixed.projector_apply,inner_self_eq_norm_sq_to_K]
  · intro j _ hj
    rw [smul_apply,Mixed.projector_apply,(orthonormal_iff_ite.mp
      (levels n).B.orthonormal j i),ite_eq_right hj,zero_smul,smul_zero]
  · simp

theorem matrix_inner (f : Index n → ℝ) (i : Index n) (v : Space (2*n)) :
    ⟪(levels n).B i,matrix f v⟫_ℂ = (f i:ℂ) * ⟪(levels n).B i,v⟫_ℂ := by
  rw [matrix,sum_apply,inner_sum,Finset.sum_eq_single i]
  · rw [smul_apply,Mixed.projector_apply,inner_smul_right,inner_smul_right]
    simp [inner_self_eq_norm_sq_to_K]
  · intro j _ hj
    rw [smul_apply,Mixed.projector_apply,inner_smul_right,inner_smul_right,
      (orthonormal_iff_ite.mp (levels n).B.orthonormal i j),ite_eq_right hj.symm,mul_zero,mul_zero]
  · simp

theorem matrix_norm {f : Index n → ℝ} (hf : ∀ i, |f i| ≤ 1) : ‖matrix f‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro v
  rw [one_mul]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [←(levels n).B.sum_sq_norm_inner_right (matrix f v),
    ←(levels n).B.sum_sq_norm_inner_right v]
  apply Finset.sum_le_sum
  intro i _
  rw [matrix_inner,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_left (by positivity) (hf _)) 2

theorem matrix_dual (f : Index n → ℝ) (A : Op (2*n)) (ha : ‖A‖ ≤ 1) :
    ‖basisTrace (matrix f*A)‖ ≤ ∑ i, |f i| := by
  rw [matrix_trace]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro i _
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  apply mul_le_of_le_one_right (abs_nonneg _)
  apply (norm_inner_le_norm _ _).trans
  rw [(levels n).B.norm_eq_one,one_mul]
  apply (A.le_opNorm _).trans
  rw [(levels n).B.norm_eq_one,mul_one]
  exact ha

theorem matrix_traceNorm (f : Index n → ℝ) : traceNorm (matrix f) = ∑ i, |f i| := by
  let g i := if 0 ≤ f i then (1:ℝ) else -1
  have hg (i : Index n) : |g i| ≤ 1 := by unfold g; split_ifs <;> norm_num
  have ht (i : Index n) : f i * expval (matrix g) ((levels n).B i) = |f i| := by
    rw [level_expval _ _ _ ((levels n).B.norm_eq_one i) (matrix_eigen g i)]
    unfold g
    split_ifs with h
    · rw [mul_one,abs_of_nonneg h]
    · rw [mul_neg_one,abs_of_neg (lt_of_not_ge h)]
  have h := matrix_mean f (matrix g)
  simp_rw [ht] at h
  have he : ‖basisTrace (matrix f*matrix g)‖ = ∑ i, |f i| :=
    le_antisymm (matrix_dual f _ (matrix_norm hg)) (h.symm.le.trans
      ((le_abs_self _).trans (Complex.abs_re_le_norm _)))
  apply IsGreatest.csSup_eq
  exact ⟨⟨matrix g,matrix_norm hg,he.symm⟩,by rintro _ ⟨A,hA,rfl⟩; exact matrix_dual _ _ hA⟩

theorem matrix_distance (f g : Index n → ℝ) : traceNorm (matrix f - matrix g) = distance f g := by
  rw [matrix_sub,matrix_traceNorm,distance]

namespace Form

variable (F : Form)

def reduced (n : ℕ) (J κ α : ℝ) := matrix (F.measured n (α*J) κ α)

theorem reduced_gibbs (J κ α : ℝ) (A : Op (2*n)) :
    Mixed.mean (F.reduced n J κ α) A =
      gibbs (F.H n J κ) (Layer.measured (2*n) A) α := by
  rw [measured_gibbs,reduced,matrix_mean]

theorem trace_common (G : Form) (J : ℝ) (hβ : 0 < β) {A : ℕ → ℝ}
    (hA : Tendsto A atTop (𝓝 β)) (h : F.effective κ β = G.effective κ β) :
    Tendsto (fun n => traceNorm (F.reduced n J κ (A n) - G.reduced n J κ (A n)))
      atTop (𝓝 0) := by
  simp_rw [reduced,matrix_distance]
  exact F.common G (fun n => A n*J) hβ hA h

theorem trace_matched (G : Form) (p : Calibration J κ β m)
    (he : F.a + F.d = G.a + G.d) (h : F.effective κ β = G.effective κ β) :
    Tendsto (fun n => traceNorm (F.reduced n J κ (F.matchedTemperature n J κ) -
      G.reduced n J κ (G.matchedTemperature n J κ))) atTop (𝓝 0) := by
  have hs (n : ℕ) : G.initial n J = F.initial n J := by rw [initial,initial,he]
  simp_rw [reduced,matrix_distance,matchedTemperature,hs]
  exact F.separate_temperatures G p (F.initial_limit J) h

end Form
end Squeezing.Layer.Thermal
