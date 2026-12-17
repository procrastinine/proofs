import Kpz.ThermalCurrent.VertexPowerCasimir
import Kpz.ThermalCurrent.VertexPowerWords

/-!
# A polynomial dimension bound without the Weyl dimension formula

The Cartan generators have norm at most the square root of the
Casimir. Taking repeated powers of a root operator increases its
Cartan frequency until the operator must vanish. Together with
the ordered span this bounds the dimension along any dominant ray.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Yangian
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.ThermalCurrent

variable {α : Type} [Fintype α] [DecidableEq α]
    {N d n : ℕ} {G : LieAlg N} {A : Rep G α} {V : Rep G (Fin d)}

namespace PowerWords

variable {I J : Type} [Fintype I] [Fintype J] {K : ℕ}
    {R : RootBasis V I J} {x : Matrix (Fin d) Unit ℂ} {ν : I → ℝ}

open scoped MatrixOrder ComplexOrder
open Filter

lemma cartan_bound [NeZero d] (R : RootBasis V I J) (a : I)
    (hc : 0 ≤ (N:ℝ)*V.cT) :
    ‖R.H a‖ ≤ Real.sqrt ((N:ℝ)*V.cT) := by
  have hp (i : I) : 0 ≤ R.H i * R.H i := by
    simpa only [star_eq_conjTranspose,R.herm] using star_mul_self_nonneg (R.H i)
  have hq (j : J) : 0 ≤ R.E j * R.F j + R.F j * R.E j :=
    add_nonneg (mul_star_self_nonneg _) (star_mul_self_nonneg _)
  have h := CStarAlgebra.norm_le_norm_of_le_of_nonneg
    ((single_le_sum (f := fun i => R.H i * R.H i)
        (fun i _ => hp i) (mem_univ a)).trans
      (le_add_of_nonneg_right (show 0 ≤ ∑ j, (R.E j * R.F j + R.F j * R.E j) from
        Finset.sum_nonneg (fun j _ => hq j)))) (hp a)
  rw [← contracted R,norm_smul,norm_one,mul_one,Complex.norm_of_nonneg hc] at h
  apply Real.le_sqrt_of_sq_le
  rw [sq,← Matrix.l2_opNorm_conjTranspose_mul_self,R.herm]
  exact h

lemma ad_power (R : RootBasis V I J) (a : I) (j : J) (K : ℕ) :
    adM (R.H a) (R.F j ^ K) = (-((K:ℂ) * (R.w a j:ℂ))) • (R.F j ^ K) := by
  induction K with
  | zero => simp [ad_apply]
  | succ K ih =>
    rw [pow_succ,ad_mul,ih,R.eig_lower,smul_mul_assoc,mul_smul_comm,← add_smul]
    congr 1
    push_cast
    ring

lemma vanishes [NeZero d] (R : RootBasis V I J) (a : I) (j : J)
    (hc : 0 ≤ (N:ℝ)*V.cT)
    (hK : 2 * Real.sqrt ((N:ℝ)*V.cT) < (K:ℝ)*|R.w a j|) :
    R.F j ^ K = 0 := by
  by_contra hn
  have he := congrArg norm (ad_power R a j K)
  rw [norm_smul,norm_neg,norm_mul,Complex.norm_natCast,Complex.norm_real,Real.norm_eq_abs] at he
  apply (mul_lt_mul_of_pos_right hK (norm_pos_iff.mpr hn)).not_ge
  rw [← he,ad_apply]
  refine (norm_sub_le _ _).trans ((add_le_add (norm_mul_le _ _) (norm_mul_le _ _)).trans ?_)
  calc ‖R.H a‖ * ‖R.F j ^ K‖ + ‖R.F j ^ K‖ * ‖R.H a‖
      = 2*‖R.H a‖*‖R.F j ^ K‖ := by ring
    _ ≤ _ := by gcongr; exact cartan_bound R a hc


omit [Fintype I] in
lemma common_cutoff {w : J → I → ℝ} (h : ∀ j, ∃ a, w j a ≠ 0) (C : ℝ) :
    ∀ᶠ s : ℕ in atTop, ∀ j, ∃ a, 2 * Real.sqrt (C * (s:ℝ)^2) <
      (((s+1)^2 : ℕ):ℝ) * |w j a| := by
  refine eventually_all.mpr fun j => ?_
  obtain ⟨a,ha⟩ := h j
  have hp := abs_pos.mpr ha
  filter_upwards [eventually_ge_atTop 1,
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (2 * Real.sqrt C / |w j a|))]
    with s hs hs'
  rw [div_lt_iff₀ hp] at hs'
  refine ⟨a,?_⟩
  rw [Real.sqrt_mul' _ (sq_nonneg _),Real.sqrt_sq (Nat.cast_nonneg s)]
  push_cast
  calc 2 * (Real.sqrt C * s)
      = (2*Real.sqrt C) * s := by ring
    _ < ((s:ℝ)*|w j a|)*s := mul_lt_mul_of_pos_right hs' (by positivity)
    _ = (s:ℝ)^2 * |w j a| := by ring
    _ ≤ _ := by gcongr; linarith

theorem columns_dimension {D : ℕ → ℕ} [∀ s, NeZero (D s)]
    {V : ∀ s, Rep G (Fin (D s))} {w : J → I → ℝ} {C : ℝ}
    (hc : ∀ᶠ s : ℕ in atTop, (V s).cT ≠ 0 ∧
      0 ≤ (N:ℝ)*(V s).cT ∧ (N:ℝ)*(V s).cT ≤ C * (s:ℝ)^2)
    (hx : ∀ᶠ s in atTop, ∃ (R : RootBasis (V s) I J) (ν : I → ℝ)
      (x : Matrix (Fin (D s)) Unit ℂ), R.rootWeight = w ∧ R.HighestColumn ν x) :
    ∀ᶠ s : ℕ in atTop, D s ≤ (s+1)^(2 * Fintype.card J) := by
  have hw : ∀ j, ∃ a, w j a ≠ 0 := by
    obtain ⟨s,R,_,_,rfl,_⟩ := hx.exists
    exact R.nonzero
  filter_upwards [hc,hx,common_cutoff hw C] with s h₁ h₂ h₃
  obtain ⟨R,ν,x,hr,hx'⟩ := h₂
  rw [pow_mul]
  apply dim_le hx' h₁.1
  intro j
  obtain ⟨a,ha⟩ := h₃ j
  rw [← hr] at ha
  exact vanishes R a j h₁.2.1
    ((mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h₁.2.2) (by norm_num : (0:ℝ) ≤ 2)).trans_lt ha)

end PowerWords
end Kpz.ThermalCurrent
