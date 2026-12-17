import Kpz.ThermalCurrent.VertexRootKilling
import Kpz.ThermalCurrent.VertexPowerScalar

/-!
# The displacement form for Levi weights

Write the displacement from the top as a nonnegative combination
of orthogonal long roots. The diagonal deficit of four for the Levi
Killing form gives a positive quadratic term in every coordinate.
-/

noncomputable section
set_option linter.unusedSectionVars false

open Matrix Finset Kpz.LaxFamily Kpz.Yangian Kpz.ThermalCurrent
open scoped Kronecker

namespace Kpz.ThermalRegister.Casimir

variable {I L J H : Type} [Fintype I] [Fintype L] [Fintype J] [Fintype H]
  {Γ : LongRoots I L} {δ : J → L → ℝ} {β : H → L → ℝ}
  {ω ρ ρ₀ : L → ℝ} {a s : ℝ}

def leviCasimir (δ : J → L → ℝ) (ρ₀ μ : L → ℝ) :=
  leviKilling δ μ μ + 2 * leviKilling δ ρ₀ μ

def leviWeight (Γ : LongRoots I L) (ω : L → ℝ) (s : ℝ) (m : I → ℝ) :=
  s • ω - Γ.lower m

lemma killing_left (δ : J → L → ℝ) (Γ : LongRoots I L) (m : I → ℝ) (u : L → ℝ) :
    leviKilling δ (Γ.lower m) u =
      ∑ i, m i * leviKilling δ (Γ.γ i) u := by
  simp only [leviKilling,LongRoots.lower,dotProduct_sum,dotProduct_smul,smul_eq_mul,
    Finset.sum_mul,Finset.mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

lemma killing_right (δ : J → L → ℝ) (Γ : LongRoots I L) (m : I → ℝ) (u : L → ℝ) :
    leviKilling δ u (Γ.lower m) =
      ∑ i, m i * leviKilling δ u (Γ.γ i) := by
  simp only [leviKilling,LongRoots.lower,dotProduct_sum,dotProduct_smul,smul_eq_mul,
    Finset.mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

lemma killing_shift (hd : ∀ j, δ j ⬝ᵥ ω = 0) (s : ℝ) (y : L → ℝ) :
    leviCasimir δ ρ₀ (s • ω - y) =
      leviKilling δ y y - 2 * leviKilling δ ρ₀ y := by
  simp only [leviCasimir,leviKilling,dotProduct_sub,dotProduct_smul,hd,smul_zero,
    zero_sub,neg_mul,mul_neg,neg_neg,Finset.sum_neg_distrib]
  rw [sub_eq_add_neg]

lemma killing_upper [DecidableEq I] (m : I → ℝ) (hm : ∀ i, 0 ≤ m i)
    (hk : ∀ i j, leviKilling δ (Γ.γ i) (Γ.γ j) ≤ if i=j then a-4 else 0) :
    leviKilling δ (Γ.lower m) (Γ.lower m) ≤ (a-4)*∑ i, (m i)^2 := by
  rw [killing_left,Finset.mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [killing_right]
  have ht := sum_le_sum (s:=univ) fun j _ => mul_le_mul_of_nonneg_left (hk i j) (hm j)
  simp only [mul_ite,mul_zero,sum_ite_eq,mem_univ,ite_true] at ht
  exact (mul_le_mul_of_nonneg_left ht (hm i)).trans_eq (by ring)

lemma weight_pair (hg : ∀ i, Γ.γ i ⬝ᵥ ω = 1) (s : ℝ) (m : I → ℝ) :
    ω ⬝ᵥ leviWeight Γ ω s m = s*(ω ⬝ᵥ ω) - ∑ i, m i := by
  rw [leviWeight,dotProduct_sub,dotProduct_smul,smul_eq_mul,
    dotProduct_comm ω (Γ.lower m)]
  simp only [LongRoots.lower,sum_dotProduct,smul_dotProduct,hg,smul_eq_mul,mul_one]

def testValue (δ : J → L → ℝ) (ω ρ ρ₀ : L → ℝ) (a s : ℝ) (μ : L → ℝ) :=
  a/4 * (rootCasimir ρ (s • ω) + rootCasimir ρ₀ μ) -
    (1/2:ℝ) * leviCasimir δ ρ₀ μ + (a^2/8-s*a/2)*(ω ⬝ᵥ μ)

def correction (δ : J → L → ℝ) (ρ₀ : L → ℝ) (a : ℝ) (γ : L → ℝ) :=
  a/2 * (ρ₀ ⬝ᵥ γ) + a^2/8 - leviKilling δ ρ₀ γ

lemma correction_sum (δ : J → L → ℝ) (Γ : LongRoots I L)
    (ρ₀ : L → ℝ) (a : ℝ) (m : I → ℝ) :
    ∑ i, correction δ ρ₀ a (Γ.γ i)*m i =
      a/2 * (ρ₀ ⬝ᵥ Γ.lower m) + a^2/8*(∑ i, m i) -
        leviKilling δ ρ₀ (Γ.lower m) := by
  rw [killing_right]
  simp only [correction,LongRoots.lower,dotProduct_sum,dotProduct_smul,smul_eq_mul,
    Finset.mul_sum,← sum_add_distrib,← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => by ring



lemma weight_norm (hg : ∀ i, Γ.γ i ⬝ᵥ ω = 1) (hr : ρ₀ ⬝ᵥ ω = 0)
    (s : ℝ) (m : I → ℝ) :
    rootCasimir ρ₀ (leviWeight Γ ω s m) = s^2*(ω ⬝ᵥ ω) - 2*s*(∑ i, m i) +
      2*∑ i, (m i)^2 - 2*(ρ₀ ⬝ᵥ Γ.lower m) := by
  have ht : Γ.lower m ⬝ᵥ ω = ∑ i, m i := by
    simp only [LongRoots.lower,sum_dotProduct,smul_dotProduct,hg,smul_eq_mul,mul_one]
  rw [rootCasimir,leviWeight,sub_dotProduct,smul_dotProduct,dotProduct_sub,
    dotProduct_smul,dotProduct_comm ω (Γ.lower m),ht,dotProduct_sub,Γ.lower_norm,
    dotProduct_smul,ht,dotProduct_sub,dotProduct_smul,hr]
  simp only [smul_eq_mul]
  ring

theorem test_value (hg : ∀ i, Γ.γ i ⬝ᵥ ω = 1) (hd : ∀ j, δ j ⬝ᵥ ω = 0)
    (hr : ρ₀ ⬝ᵥ ω = 0) (ρ : L → ℝ) (a s : ℝ) (m : I → ℝ) :
    testValue δ ω ρ ρ₀ a s (leviWeight Γ ω s m) =
      (a/2)*(∑ i, (m i)^2) - leviKilling δ (Γ.lower m) (Γ.lower m)/2 -
      (∑ i, correction δ ρ₀ a (Γ.γ i)*m i) +
      s*(a/2*(ρ ⬝ᵥ ω) + a^2/8*(ω ⬝ᵥ ω)) := by
  rw [testValue,weight_norm hg hr,weight_pair hg,rootCasimir_scale,
    correction_sum,leviWeight,killing_shift hd]
  ring

def correctionCost (δ : J → L → ℝ) (Γ : LongRoots I L) (ρ₀ : L → ℝ) (a : ℝ) :=
  ∑ i, correction δ ρ₀ a (Γ.γ i)^2

theorem test_lower [DecidableEq I]
    (hg : ∀ i, Γ.γ i ⬝ᵥ ω = 1) (hd : ∀ j, δ j ⬝ᵥ ω = 0)
    (hr : ρ₀ ⬝ᵥ ω = 0) (hdm : DominantRay ω ρ)
    (hk : ∀ i j, leviKilling δ (Γ.γ i) (Γ.γ j) ≤ if i=j then a-4 else 0)
    (ha : 0 < a) (hs : 1 ≤ s) (m : I → ℝ) (hm : ∀ i, 0 ≤ m i) :
    (∑ i, m i)^2 ≤ (Fintype.card I + 1 : ℝ) *
      (testValue δ ω ρ ρ₀ a s (leviWeight Γ ω s m) + s*correctionCost δ Γ ρ₀ a) := by
  have hl := killing_upper m hm hk
  have ht (i : I) : correction δ ρ₀ a (Γ.γ i)*m i ≤
      (m i)^2 + correction δ ρ₀ a (Γ.γ i)^2 := by
    nlinarith [sq_nonneg (m i-correction δ ρ₀ a (Γ.γ i))]
  have hu := sum_le_sum (s:=univ) (fun i _ => ht i)
  rw [sum_add_distrib] at hu
  have hp := hdm.positive
  have hv := hdm.nonzero
  have h₀ : 0 ≤ s := by linarith
  have hx := le_mul_of_one_le_left
    (show 0 ≤ correctionCost δ Γ ρ₀ a from sum_nonneg fun _ _ => sq_nonneg _) hs
  refine (sq_sum_le_card_mul_sum_sq (s:=univ) (f:=m)).trans ?_
  rw [card_univ,test_value hg hd hr]
  refine mul_le_mul (le_add_of_nonneg_right (by norm_num)) ?_
    (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
  unfold correctionCost at hx ⊢
  have ho : 0 ≤ s*(a/2*(ρ ⬝ᵥ ω) + a^2/8*(ω ⬝ᵥ ω)) := by positivity
  linarith only [hl,hu,hx,ho]

end Kpz.ThermalRegister.Casimir
