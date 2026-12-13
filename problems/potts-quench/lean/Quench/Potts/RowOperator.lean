module

public import Quench.Potts.RowEvolution
public import Quench.Potts.RowPowers
public import Quench.Protocol.Evolution
public import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# Operator norm comparison of a power of the paired transfer and heat evolution
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Potts

open Matrix Real Protocol Cubic
open scoped Matrix.Norms.L2Operator InnerProductSpace

variable {J C : Type*} [Fintype C] [DecidableEq C] [Nonempty C] [Fintype J] [DecidableEq J]
  {n k : ℕ} {l : ℝ} {P : Bulk l}

/-- An estimate on every joint eigenline gives a bound in the complex
Euclidean operator norm, without a factor for the multiplicity. -/
theorem row_operator {s : Equiv.Perm J} {A : Matrix (J → C) (J → C) ℂ} {M : ℝ}
    (hM : 0 ≤ M) (h : ∀ L : RowLine C s, ∃ c : ℂ, A *ᵥ L.v = c • L.v ∧ ‖c‖ ≤ M) :
    ‖A‖ ≤ M := by
  classical
  obtain ⟨b,hb⟩ := row_basis s (Equiv.refl C)
  have he (i : J → C) : ∃ c : ℂ, toEuclideanCLM (n := J → C) (𝕜 := ℂ) A (b i) = c • b i ∧ ‖c‖ ≤ M := by
    obtain ⟨L,hL,_⟩ := hb i
    obtain ⟨c,hc,hn⟩ := h L
    refine ⟨c,WithLp.ofLp_injective 2 ?_,hn⟩
    change A *ᵥ (b i).ofLp = c • (b i).ofLp
    rw [← hL,hc]
  choose z hz hz' using he
  have hv : (toEuclideanCLM (n := J → C) (𝕜 := ℂ) A).toLinearMap = spectralMap b z := by
    apply b.toBasis.ext
    intro i
    rw [OrthonormalBasis.coe_toBasis,spectralMap_basis]
    exact hz i
  rw [← l2_opNorm_toEuclideanCLM]
  apply ContinuousLinearMap.opNorm_le_bound _ hM
  intro x
  change ‖(toEuclideanCLM (n := J → C) (𝕜 := ℂ) A).toLinearMap x‖ ≤ _
  rw [hv]
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow,← b.sum_sq_norm_inner_right,← b.sum_sq_norm_inner_right x,mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [spectralMap_coordinate,norm_mul,mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hz' i) 2) (sq_nonneg _)

namespace Calibrated

variable (D : Calibrated C P) (Ω : Vacuum (finRotate n) C)
include D

/-- Comparison at any positive length. All powers are on the full
configuration space, without projection to a symmetry sector. -/
theorem operator_bound (hn : 0 < n) (hk : 1 ≤ k) :
    ‖pairMatrix Ω l (1/2)^k - (heat (finRotate n) Ω.energy (k / velocity l)).map Complex.ofReal‖ ≤
      powerConstant * (27/(k:ℝ)^2 + k*(1/(n:ℝ))^3) := by
  apply row_operator (s := finRotate n) (mul_nonneg powerConstant_pos.le (by positivity))
  intro L
  refine ⟨↑(L.square Ω l ^ k - exp (-(k * L.gap Ω l)) : ℝ),?_,?_⟩
  · rw [sub_mulVec,L.square_action Ω D.count D.ang D.acute,L.heat_action Ω l k,
      Complex.ofReal_sub,sub_smul]
  · rw [Complex.norm_real,Real.norm_eq_abs]
    exact D.power_bound L Ω hn hk

theorem square (hn : 0 < n) {a b : ℝ} (ha : 0 < a) (h₁ : a*n ≤ k) (h₂ : (k:ℝ) ≤ b*n) :
    ‖pairMatrix Ω l (1/2)^k - (heat (finRotate n) Ω.energy (k / velocity l)).map Complex.ofReal‖ ≤
      aspect a b / (n:ℝ)^2 := by
  have hk : 0 < k := by exact_mod_cast (lt_of_lt_of_le (by positivity) h₁ : (0:ℝ)<k)
  exact (D.operator_bound Ω hn hk).trans (aspect_bound hn ha h₁ h₂)

end Calibrated

end Quench.Potts
end
