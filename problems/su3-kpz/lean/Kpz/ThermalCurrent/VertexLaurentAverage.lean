import Kpz.ThermalCurrent.VertexLaurentPair

/-!
# Variance of an average with a uniform long-lag estimate

Only the short-lag pairs cost the variance from the preceding scale.
-/

noncomputable section
set_option linter.unusedSectionVars false

open Matrix Finset Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.ThermalCurrent

variable {α : Type} [Fintype α] [DecidableEq α]
    {N d s : ℕ} {G : LieAlg N} {V : Rep G (Fin d)} {h : ℝ}

open Kpz.Profile Kpz.ThermalRegister

namespace Laurent

variable {β γ δ : Type} [Fintype β] [DecidableEq β]
    [Fintype γ] [DecidableEq γ] [Fintype δ] [DecidableEq δ]
    {t k : ℕ}

open Kpz.Yangian.Mixed
open PowerSeries (coeff)

open ShortRoot

open Kpz.Lax Kpz.Profile.Cut Kpz.Rows.Finite

variable {m n : ℕ}

open Kpz.ThermalTransport.Auxiliary

variable {T : Ladder V h} {Q : RationalSquare V} {u : ℝ}
    {A B D : List (Slot T α)} {i j r : Slot T α}

variable [NeZero d]

namespace Network

variable (W : Network T)


def avg (K : ℕ) (Y : ℕ → Mat α) := (K:ℂ)⁻¹ • ∑ i ∈ range K, Y i

lemma avg_map (F : Mat α →ₗ[ℂ] Mat β) (K : ℕ) (Y : ℕ → Mat α) :
    F (avg K Y) = avg K (fun i => F (Y i)) := by
  rw [avg,map_smul,map_sum]
  rfl

lemma avg_smul (K : ℕ) (Y : ℕ → Mat α) :
    normalizedHS (avg K Y) =
      (K:ℝ)⁻¹ * normalizedHS (∑ i ∈ range K, Y i) := by
  rw [avg,normalizedHS,hn_smul,norm_inv,Complex.norm_natCast,mul_div_assoc]
  rfl

lemma avg_le {K : ℕ} {Y : ℕ → Mat α} {C : ℝ}
    (hK : 0 < K) (hb : ∀ i < K, normalizedHS (Y i) ≤ C) :
    normalizedHS (avg K Y) ≤ C := by
  rw [avg_smul,inv_mul_le_iff₀ (by positivity)]
  calc
    _ ≤ ∑ i ∈ range K, normalizedHS (Y i) := by
      simp only [normalizedHS,← Finset.sum_div]
      exact div_le_div_of_nonneg_right (hn_sum_le _ _) (Real.sqrt_nonneg _)
    _ ≤ ∑ _ ∈ range K, C := sum_le_sum fun i hi => hb i (mem_range.mp hi)
    _ = _ := by rw [sum_const,card_range,nsmul_eq_mul]

lemma avg_sq (K : ℕ) (Y : ℕ → Mat α) :
    normalizedHS (avg K Y) ^ 2 =
      ((K:ℝ)⁻¹)^2 * ∑ i ∈ range K, ∑ j ∈ range K, (paired (Y i) (Y j)).re := by
  rw [avg_smul,mul_pow,← paired_self]
  simp only [paired,conjTranspose_sum,Finset.sum_mul,Finset.mul_sum,ntr_sum,Complex.re_sum]
  rw [sum_comm]

lemma diag_region (K l i : ℕ) {μ F : ℝ} (hμ : 0 ≤ μ) (a : ℕ → ℝ)
    (h₁ : ∀ j < K, a j ≤ μ + F) (h₂ : ∀ j < K, i+l < j ∨ j+l < i → a j ≤ F) :
    ∑ j ∈ range K, a j ≤ (2*l+1:ℕ)*μ + K*F := by
  let I := Icc (i-l) (i+l)
  have hm (j : ℕ) (hj : j < K) : a j ≤ (if j ∈ I then μ else 0) + F := by
    split
    · exact h₁ j hj
    · next h =>
      rw [zero_add]
      apply h₂ j hj
      rw [show I = Icc (i-l) (i+l) from rfl,mem_Icc] at h
      omega
  refine (sum_le_sum (fun j hj => hm j (mem_range.mp hj))).trans ?_
  rw [sum_add_distrib,←sum_filter,sum_const,sum_const,card_range,nsmul_eq_mul,nsmul_eq_mul]
  apply add_le_add_left
  apply mul_le_mul_of_nonneg_right _ hμ
  have hh : ((range K).filter fun j => j ∈ I).card ≤ I.card :=
    card_le_card fun j hj => (mem_filter.mp hj).2
  apply Nat.cast_le.mpr
  apply hh.trans
  unfold I
  rw [Nat.card_Icc]
  omega

lemma avg_bound {K l : ℕ} {Y : ℕ → Mat α} {μ F : ℝ}
    (hK : 0 < K) (hμ : 0 ≤ μ) (hF : 0 ≤ F)
    (hb : ∀ i < K, normalizedHS (Y i)^2 ≤ μ)
    (hd : ∀ i j : ℕ, i+l < j → j < K → (paired (Y i) (Y j)).re ≤ F) :
    normalizedHS (avg K Y)^2 ≤ ((2*l+1:ℕ):ℝ)/K * μ + F := by
  have he (i j : ℕ) (hi : i < K) (hj : j < K) :
      (paired (Y i) (Y j)).re ≤ μ + F := by
    apply (Complex.re_le_norm _).trans
    apply (paired_norm ..).trans
    nlinarith [hb i hi,hb j hj,sq_nonneg (normalizedHS (Y i) - normalizedHS (Y j))]
  have hc (i j : ℕ) (hi : i < K) (hj : j < K) (h : i+l < j ∨ j+l < i) :
      (paired (Y i) (Y j)).re ≤ F := by
    rcases h with h|h
    · exact hd i j h hj
    · rw [paired_flip]
      exact hd j i h hi
  rw [avg_sq]
  refine (mul_le_mul_of_nonneg_left (sum_le_sum fun i hi =>
    diag_region K l i hμ _ (fun j hj => he i j (mem_range.mp hi) hj)
      (fun j hj => hc i j (mem_range.mp hi) hj)) (sq_nonneg ((K:ℝ)⁻¹))).trans ?_
  rw [sum_const,card_range,nsmul_eq_mul]
  have hK' : 0 < (K:ℝ) := by positivity
  exact le_of_eq (by field_simp)

end Network
end Laurent
end Kpz.ThermalCurrent
