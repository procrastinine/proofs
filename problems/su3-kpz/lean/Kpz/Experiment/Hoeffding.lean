import Kpz.Lax.Site
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Hoeffding's inequality for the uniform law on colour configurations

Under the uniform law on `Cfg d L = (Fin d)^L` the colours of different sites are independent.
For a centred colour function `μ` (`Σ_c μ_c = 0`, `|μ_c| ≤ M`) and site weights `a`, the sum
`Σ_i a_i μ(σ_i)` satisfies `P(|Σ| ≥ v) ≤ 2 exp(-v²/(2M²B))` whenever `Σ_i a_i² ≤ B`
(`hoeffding_cfg`).  This is the form of Hoeffding's inequality used in the proofs of thm:wall and
thm:transfer-moments.
-/
noncomputable section
open Finset Real
namespace Kpz.Experiment
open Kpz.Lax
variable {d : ℕ} [NeZero d]

/-- Hoeffding's lemma for a centred bounded function on `Fin d` under the uniform law. -/
theorem hoeffding_one {μ : Fin d → ℝ} (hμ : ∑ c, μ c = 0) {M : ℝ} (hM0 : 0 < M)
    (hM : ∀ c, |μ c| ≤ M) (s : ℝ) :
    (∑ c, exp (s * μ c)) / d ≤ exp (s ^ 2 * M ^ 2 / 2) := by
  have hd : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  have hpt (c : Fin d) : exp (s * μ c) ≤ cosh (s * M) + μ c / M * sinh (s * M) := by
    have hc := abs_le.mp (hM c)
    set a := (M - μ c) / (2 * M) with ha
    set b := (M + μ c) / (2 * M) with hb
    have ha0 : 0 ≤ a := div_nonneg (by linarith) (by positivity)
    have hb0 : 0 ≤ b := div_nonneg (by linarith) (by positivity)
    have hab : a + b = 1 := by rw [ha, hb]; field_simp; ring
    have hconv := convexOn_exp.2 (Set.mem_univ (s * -M)) (Set.mem_univ (s * M)) ha0 hb0 hab
    have hx : a • (s * -M) + b • (s * M) = s * μ c := by
      rw [ha, hb, smul_eq_mul, smul_eq_mul]; field_simp; ring
    rw [hx] at hconv
    refine hconv.trans (le_of_eq ?_)
    rw [Real.cosh_eq, Real.sinh_eq, ha, hb, smul_eq_mul, smul_eq_mul, show s * -M = -(s * M) by ring]
    field_simp
    ring
  calc (∑ c, exp (s * μ c)) / d ≤ (∑ c, (cosh (s * M) + μ c / M * sinh (s * M))) / d :=
        div_le_div_of_nonneg_right (Finset.sum_le_sum fun c _ => hpt c) hd.le
    _ = cosh (s * M) := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_div, hμ]
        simp [hd.ne']
    _ ≤ exp ((s * M) ^ 2 / 2) := Real.cosh_le_exp_half_sq _
    _ = _ := by rw [mul_pow]

/-- The moment generating function of a weighted colour sum factorizes over the sites. -/
theorem mgf_cfg_prod {L : ℕ} (μ : Fin d → ℝ) (a : Fin L → ℝ) (s : ℝ) :
    (∑ σ : Cfg d L, exp (s * ∑ i, a i * μ (σ i))) / (d : ℝ) ^ L =
      ∏ i, ((∑ c, exp (s * a i * μ c)) / d) := by
  have h := Finset.prod_univ_sum (fun _ : Fin L => (Finset.univ : Finset (Fin d)))
    (fun i c => exp (s * a i * μ c))
  rw [Fintype.piFinset_univ] at h
  rw [Finset.prod_div_distrib, h, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1
  apply Finset.sum_congr rfl
  intro σ _
  rw [← Real.exp_sum, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- One-sided Chernoff bound for a weighted colour sum under the uniform law. -/
theorem chernoff_cfg {L : ℕ} {μ : Fin d → ℝ} (hμ : ∑ c, μ c = 0) {M : ℝ} (hM0 : 0 < M)
    (hM : ∀ c, |μ c| ≤ M) (a : Fin L → ℝ) {B : ℝ} (hB0 : 0 < B) (hB : ∑ i, a i ^ 2 ≤ B)
    {v : ℝ} (hv : 0 ≤ v) :
    (∑ σ : Cfg d L, if v ≤ ∑ i, a i * μ (σ i) then (1 : ℝ) else 0) / (d : ℝ) ^ L ≤
      exp (-(v ^ 2 / (2 * M ^ 2 * B))) := by
  have hd : (0 : ℝ) < (d : ℝ) ^ L := pow_pos (Nat.cast_pos.mpr (NeZero.pos d)) L
  set s := v / (M ^ 2 * B) with hs
  have hs0 : 0 ≤ s := div_nonneg hv (by positivity)
  have hpt (σ : Cfg d L) : (if v ≤ ∑ i, a i * μ (σ i) then (1 : ℝ) else 0) ≤
      exp (-(s * v)) * exp (s * ∑ i, a i * μ (σ i)) := by
    split_ifs with h
    · rw [← Real.exp_add]
      apply Real.one_le_exp
      nlinarith [mul_le_mul_of_nonneg_left h hs0]
    · positivity
  have hprod : ∏ i : Fin L, ((∑ c, exp (s * a i * μ c)) / d) ≤ exp (s ^ 2 * M ^ 2 * B / 2) := by
    calc ∏ i : Fin L, ((∑ c, exp (s * a i * μ c)) / d)
        ≤ ∏ i : Fin L, exp ((s * a i) ^ 2 * M ^ 2 / 2) :=
          Finset.prod_le_prod₀ (fun i _ => by positivity)
            (fun i _ => hoeffding_one hμ hM0 hM (s * a i))
      _ = exp (∑ i : Fin L, (s * a i) ^ 2 * M ^ 2 / 2) := (Real.exp_sum _ _).symm
      _ ≤ exp (s ^ 2 * M ^ 2 * B / 2) := by
          apply Real.exp_le_exp.mpr
          have : (∑ i : Fin L, (s * a i) ^ 2 * M ^ 2 / 2) = s ^ 2 * M ^ 2 / 2 * ∑ i, a i ^ 2 := by
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
          rw [this]
          calc s ^ 2 * M ^ 2 / 2 * ∑ i, a i ^ 2 ≤ s ^ 2 * M ^ 2 / 2 * B :=
                mul_le_mul_of_nonneg_left hB (by positivity)
            _ = _ := by ring
  calc (∑ σ : Cfg d L, if v ≤ ∑ i, a i * μ (σ i) then (1 : ℝ) else 0) / (d : ℝ) ^ L
      ≤ (∑ σ : Cfg d L, exp (-(s * v)) * exp (s * ∑ i, a i * μ (σ i))) / (d : ℝ) ^ L :=
        div_le_div_of_nonneg_right (Finset.sum_le_sum fun σ _ => hpt σ) hd.le
    _ = exp (-(s * v)) * ∏ i, ((∑ c, exp (s * a i * μ c)) / d) := by
        rw [← Finset.mul_sum, mul_div_assoc, mgf_cfg_prod]
    _ ≤ exp (-(s * v)) * exp (s ^ 2 * M ^ 2 * B / 2) :=
        mul_le_mul_of_nonneg_left hprod (by positivity)
    _ = exp (-(v ^ 2 / (2 * M ^ 2 * B))) := by
        rw [← Real.exp_add]; congr 1; rw [hs]; field_simp; ring

/-- **Hoeffding's inequality** for a weighted colour sum under the uniform law on configurations:
`P(|Σ_i a_i μ(σ_i)| ≥ v) ≤ 2 exp(-v²/(2M²B))` if `Σ_c μ_c = 0`, `|μ_c| ≤ M` and `Σ_i a_i² ≤ B`. -/
theorem hoeffding_cfg {L : ℕ} {μ : Fin d → ℝ} (hμ : ∑ c, μ c = 0) {M : ℝ} (hM0 : 0 < M)
    (hM : ∀ c, |μ c| ≤ M) (a : Fin L → ℝ) {B : ℝ} (hB0 : 0 < B) (hB : ∑ i, a i ^ 2 ≤ B)
    {v : ℝ} (hv : 0 ≤ v) :
    (∑ σ : Cfg d L, if v ≤ |∑ i, a i * μ (σ i)| then (1 : ℝ) else 0) / (d : ℝ) ^ L ≤
      2 * exp (-(v ^ 2 / (2 * M ^ 2 * B))) := by
  have hd : (0 : ℝ) < (d : ℝ) ^ L := pow_pos (Nat.cast_pos.mpr (NeZero.pos d)) L
  have h₁ := chernoff_cfg hμ hM0 hM a hB0 hB hv
  have h₂ := chernoff_cfg hμ hM0 hM (fun i => -a i) hB0 (by simpa using hB) hv
  have hpt (σ : Cfg d L) : (if v ≤ |∑ i, a i * μ (σ i)| then (1 : ℝ) else 0) ≤
      (if v ≤ ∑ i, a i * μ (σ i) then (1 : ℝ) else 0) +
        (if v ≤ ∑ i, -a i * μ (σ i) then (1 : ℝ) else 0) := by
    have hneg : (∑ i, -a i * μ (σ i)) = -∑ i, a i * μ (σ i) := by
      rw [← Finset.sum_neg_distrib]; apply Finset.sum_congr rfl; intro i _; ring
    rw [hneg]
    by_cases h : v ≤ |∑ i, a i * μ (σ i)|
    · rw [if_pos h]
      rcases le_abs.mp h with h' | h'
      · rw [if_pos h']; split_ifs <;> norm_num
      · rw [if_pos h']; split_ifs <;> norm_num
    · rw [if_neg h]; split_ifs <;> norm_num
  calc (∑ σ : Cfg d L, if v ≤ |∑ i, a i * μ (σ i)| then (1 : ℝ) else 0) / (d : ℝ) ^ L
      ≤ (∑ σ : Cfg d L, ((if v ≤ ∑ i, a i * μ (σ i) then (1 : ℝ) else 0) +
          (if v ≤ ∑ i, -a i * μ (σ i) then (1 : ℝ) else 0))) / (d : ℝ) ^ L :=
        div_le_div_of_nonneg_right (Finset.sum_le_sum fun σ _ => hpt σ) hd.le
    _ ≤ 2 * exp (-(v ^ 2 / (2 * M ^ 2 * B))) := by
        rw [Finset.sum_add_distrib, add_div]; linarith

end Kpz.Experiment
