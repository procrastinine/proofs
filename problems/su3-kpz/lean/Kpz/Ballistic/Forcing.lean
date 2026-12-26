import Kpz.Ballistic.Mixture

/-!
# A summable error from conditioning on the length of the interval

A block has zero mean before the total length is specified. With
the length fixed, its contribution is multiplied by the renewal
probability at the remaining length. Subtracting its limit gives
a summable error. The missing blocks that are longer than the
interval cost at most one additional moment of the length.
-/

noncomputable section

open Matrix Finset Filter Kpz.Lax Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.ThermalState
open Kpz.ThermalState.Block Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.ThermalCurrent
open scoped Matrix.Norms.L2Operator Topology InnerProductSpace ComplexConjugate Kronecker

namespace Kpz.Ballistic

namespace Renewal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (L : Law)

def start (Y : ℕ → E) (n : ℕ) :=
  ∑ j ∈ range (n+1), (L.w j:ℂ) • (L.u (n-j):ℂ) • Y j

def error (j n : ℕ) := (if j ≤ n then L.u (n-j) else 0) - L.c

lemma error_row (j : ℕ) :
    Summable (fun n => |error L j n|) ∧
      (∑' n, |error L j n|) ≤ j * L.c + L.K*(1-L.ρ)⁻¹ := by
  have hh := (hasSum_geometric_of_lt_one L.rate.le L.small).mul_left L.K
  have ht (n : ℕ) : |error L j (n+j)| ≤ L.K * L.ρ^n := by
    simpa only [error,ite_eq_left (Nat.le_add_left j n),Nat.add_sub_cancel] using L.error n
  have hs : Summable (fun n => |error L j n|) := (summable_nat_add_iff j).mp (Summable.of_nonneg_of_le
    (fun _ => abs_nonneg _) ht hh.summable)
  refine ⟨hs,?_⟩
  rw [← hs.sum_add_tsum_nat_add j]
  refine add_le_add (le_of_eq ?_) (((summable_nat_add_iff _).mpr hs).tsum_le_tsum ht
    hh.summable |>.trans_eq hh.tsum_eq)
  have he (n) (hn : n ∈ range j) : |error L j n| = L.c := by
    rw [error,ite_eq_right (not_le.mpr (mem_range.mp hn)),zero_sub,abs_neg,abs_of_pos L.cpos]
  rw [sum_congr rfl he,sum_const,card_range,nsmul_eq_mul]

lemma mean_summable {Y : ℕ → E} {C : ℝ}
    (hy : ∀ j, ‖Y j‖ ≤ (↑(j+1:ℕ):ℝ) * C) :
    Summable (fun j => (L.w j:ℂ) • Y j) := by
  refine Summable.of_norm_bounded ((L.length_moment 1).mul_right C) fun j => ?_
  rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg (L.wpos _).le,pow_one,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hy j) (L.wpos _).le

private lemma error_estimate {a C : ℝ} {j : ℕ} (ha : 0 ≤ a) (hb : a ≤ (↑(j+1:ℕ):ℝ) * C) :
    (∑' n, L.w j * a * |error L j n|) ≤
      L.w j * (↑(j+1:ℕ):ℝ)^2 * (C * (L.c + L.K*(1-L.ρ)⁻¹)) := by
  rw [tsum_mul_left]
  have h := (L.wpos j).le
  have hk := mul_nonneg L.bound (inv_nonneg.mpr (sub_nonneg.mpr L.small.le))
  have hc := L.cpos
  have he : (j:ℝ) * L.c + L.K*(1-L.ρ)⁻¹ ≤
      (↑(j+1:ℕ):ℝ) * (L.c + L.K*(1-L.ρ)⁻¹) := by
    push_cast
    nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) j) hk]
  calc
    _ ≤ L.w j * (↑(j+1:ℕ) * C) * (↑(j+1:ℕ) * (L.c + L.K*(1-L.ρ)⁻¹)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hb h) ((error_row L j).2.trans he)
        (tsum_nonneg fun _ => abs_nonneg _) (mul_nonneg h (ha.trans hb))
    _ = _ := by ring

omit [NormedSpace ℂ E] [CompleteSpace E] in
lemma error_moment {Y : ℕ → E} {C : ℝ}
    (hy : ∀ j, ‖Y j‖ ≤ (↑(j+1:ℕ):ℝ) * C) :
    Summable (fun p : ℕ × ℕ => L.w p.1 * ‖Y p.1‖ * |error L p.1 p.2|) := by
  let f : ℕ × ℕ → ℝ := fun p => L.w p.1 * ‖Y p.1‖ * |error L p.1 p.2|
  have hf : 0 ≤ f := fun p => mul_nonneg (mul_nonneg (L.wpos p.1).le
    (norm_nonneg (Y p.1))) (abs_nonneg (error L p.1 p.2))
  apply (summable_prod_of_nonneg hf).mpr
  constructor
  · intro j
    exact (error_row L j).1.mul_left (L.w j * ‖Y j‖)
  · have hh := (L.length_moment 2).mul_right (C * (L.c + L.K*(1-L.ρ)⁻¹))
    have he (j : ℕ) : (∑' n, f (j,n)) ≤
        L.w j * (↑(j+1:ℕ):ℝ)^2 * (C * (L.c + L.K*(1-L.ρ)⁻¹)) :=
      error_estimate L (a:=‖Y j‖) (C:=C) (j:=j) (norm_nonneg (Y j)) (hy j)
    exact hh.of_nonneg_of_le (fun j => tsum_nonneg (fun n => hf (j,n))) he

omit [CompleteSpace E] in
theorem start_summable {Y : ℕ → E} {C : ℝ}
    (hy : ∀ j, ‖Y j‖ ≤ (↑(j+1:ℕ):ℝ) * C)
    (hz : HasSum (fun j => (L.w j:ℂ) • Y j) 0) : Summable (fun n => ‖start L Y n‖) := by
  have hs := (error_moment L hy).prod_symm
  refine hs.prod.of_nonneg_of_le (fun _ => norm_nonneg _) fun n => ?_
  let G (j : ℕ) := (L.w j:ℂ) • (↑(if j ≤ n then L.u (n-j) else 0):ℂ) • Y j
  have ht : HasSum G (start L Y n) := by
    have hf : HasSum G (∑ j ∈ range (n+1), G j) := hasSum_sum_of_ne_finset_zero (by
      intro j hj
      have hb : ¬ j ≤ n := fun e => hj (mem_range.mpr (Nat.lt_succ_of_le e))
      simp [G,hb])
    have he : (∑ j ∈ range (n+1), G j) = start L Y n :=
      sum_congr rfl fun j hj => by dsimp [G]; rw [ite_eq_left (Nat.le_of_lt_succ (mem_range.mp hj))]
    rwa [he] at hf
  unfold G at ht
  have ha := ht.sub (hz.const_smul (L.c:ℂ))
  rw [smul_zero,sub_zero] at ha
  refine ha.norm_le_of_bounded (hs.prod_factor n).hasSum fun j => ?_
  rw [smul_comm (L.c:ℂ),← smul_sub,← sub_smul,norm_smul,norm_smul,
    ← Complex.ofReal_sub,Complex.norm_real,Complex.norm_real,
    Real.norm_of_nonneg (L.wpos _).le,Real.norm_eq_abs]
  change _ ≤ L.w j * ‖Y j‖ * |error L j n|
  unfold error
  exact le_of_eq (by ring)

end Renewal

end Kpz.Ballistic
