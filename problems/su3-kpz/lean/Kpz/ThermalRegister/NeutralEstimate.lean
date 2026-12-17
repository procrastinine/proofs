import Kpz.ThermalRegister.DegreeSlices

/-!
# Levi energy on a fixed degree

A displacement by k orthogonal long roots, counted with multiplicity,
changes the Levi Casimir by at most a quadratic polynomial in k
after subtracting its leading linear decrease.
-/

noncomputable section
set_option linter.unusedSectionVars false

open Matrix Finset
open scoped Kronecker Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace Kpz.ThermalRegister

open Kpz.ThermalState Kpz.ThermalState.Block Kpz.ThermalTransport.Auxiliary Kpz.ThermalCurrent
open Kpz.CurrentBound Kpz.Rows Kpz.Lax Kpz.LaxFamily Kpz.Setting Kpz.Yangian

variable {N d : ℕ} {S : Setting N d} {α : Type} [Fintype α] [DecidableEq α]
  (A : Rep S.𝔤 α)

variable {A} {Sec : LaxData.Sectors A.T}
  {ι : Type} [Fintype ι] [DecidableEq ι]
  {U : Matrix (α × ι) (α × ι) ℂ} {P : Matrix ι ι ℂ}

namespace Casimir

variable {e : Fin (Sec.k+1) → ℝ} {R : Gate α d}
  {J : Fin N → Matrix ι ι ℂ} {X : Matrix ι ι ℂ} {c : ℝ}

variable [Nonempty α] [NeZero d] {B : Rep S.𝔤 (Fin N)}

variable {s : ℝ} {x : Fin N → ℝ} {H : Matrix α α ℂ} {p : One N}

variable {I J K L R : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L] [Fintype R]
  {Γ : LongRoots I L} {δ : J → L → ℝ} {β : K → L → ℝ}
  {ω ρ ρ₀ : L → ℝ} {W : Matrix α α ℂ} {k : ℝ}

variable (D : LeviBranch A B x s Γ δ ω ρ₀ R)
  (hω : x ⬝ᵥ x = ω ⬝ᵥ ω) (hg : ∀ i, Γ.γ i ⬝ᵥ ω = 1)
  (hb : IsAdjoint B) (hw : B.act x*B.act x*B.act x=B.act x)

def leviRadius (Γ : LongRoots I L) (ρ₀ : L → ℝ) := ∑ i, |ρ₀ ⬝ᵥ Γ.γ i|

lemma leviRadius_nonneg (Γ : LongRoots I L) (ρ₀ : L → ℝ) : 0 ≤ leviRadius Γ ρ₀ :=
  sum_nonneg fun _ _ => abs_nonneg _

include hg in
lemma neutral_weight (hr : ρ₀ ⬝ᵥ ω = 0)
    (m : I → ℝ) (hm : ∀ i, 0 ≤ m i) (s : ℝ) :
    rootCasimir ρ₀ (leviWeight Γ ω s m) ≤ s^2*(ω ⬝ᵥ ω) - 2*s*(∑ i, m i) +
      2*(∑ i, m i)^2 + 2*leviRadius Γ ρ₀*(∑ i, m i) := by
  have ha : ∑ i, (m i)^2 ≤ (∑ i, m i)^2 := by
    rw [sq (∑ i, m i),Finset.mul_sum]
    exact sum_le_sum fun i _ => by
      rw [sq]
      exact mul_le_mul_of_nonneg_right
        (single_le_sum (f:=m) (fun j _ => hm j) (mem_univ _)) (hm _)
  have hb : -(ρ₀ ⬝ᵥ Γ.lower m) ≤ leviRadius Γ ρ₀*(∑ i, m i) := by
    simp only [LongRoots.lower,dotProduct_sum,dotProduct_smul,smul_eq_mul,
      ← Finset.sum_neg_distrib,Finset.mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [← mul_neg,mul_comm]
    exact mul_le_mul_of_nonneg_right
      ((neg_le_abs _).trans (single_le_sum (f:=fun j => |ρ₀ ⬝ᵥ Γ.γ j|)
        (fun _ _ => abs_nonneg _) (mem_univ i))) (hm _)
  rw [weight_norm hg hr]
  linarith

namespace LeviBranch

include D hω hg

lemma top (h : WeightLine A s x H) : degree A s x * H = 0 := by
  have he : ip H (degree A s x * H) = 0 := by
    rw [degree,sub_mul,smul_mul_assoc,Matrix.one_mul,ip_sub',ip_scale',ip_self,h.norm,h.act,
      mul_one,sub_self]
  have hd (j : R) : degree A s x * D.P j = ((D.level j:ℝ):ℂ) • D.P j := by
    rw [Complex.ofReal_natCast,D.degree_P hω hg]
  rw [D.diagonal hd] at he
  have hz := (sum_eq_zero_iff_of_nonneg
    (fun j _ => by positivity : ∀ j ∈ univ, 0 ≤ (D.level j:ℝ)*hn (D.P j * H)^2)).mp he
  conv_lhs => rhs; rw [← Matrix.one_mul H,← D.total,Finset.sum_mul]
  rw [Finset.mul_sum]
  refine sum_eq_zero fun j _ => ?_
  rw [← Matrix.mul_assoc,hd,smul_mul_assoc]
  rcases mul_eq_zero.mp (hz j (mem_univ _)) with hj|hj
  · rw [hj,Complex.ofReal_zero,zero_smul]
  rw [hn_eq_zero (sq_eq_zero_iff.mp hj),smul_zero]

lemma fixed_slice (h : degree A s x * W = (k:ℂ) • W) (j : R)
    (hj : (D.level j:ℝ) ≠ k) : D.P j*W=0 :=
  projection_orth (a:=(D.level j:ℝ)) (degree_herm A s x) (D.herm j)
    (by rw [Complex.ofReal_natCast,D.degree_P hω hg]) h hj

lemma neutral_upper (hr : ρ₀ ⬝ᵥ ω = 0) (h : degree A s x * W = (k:ℂ) • W) :
    ip W (quadratic A (zeroMetric B x) * W) ≤
      (s^2*(x ⬝ᵥ x) - 2*s*k + 2*k^2 + 2*leviRadius Γ ρ₀*k) * hn W^2 := by
  rw [D.diagonal D.metric,← D.mass W,Finset.mul_sum,hω]
  refine sum_le_sum fun j _ => ?_
  by_cases hj : (D.level j:ℝ) = k
  · simp only [level,Nat.cast_sum] at hj
    rw [← hj]
    exact mul_le_mul_of_nonneg_right
      (neutral_weight hg hr _ (fun i => Nat.cast_nonneg (D.m j i)) s) (sq_nonneg _)
  rw [D.fixed_slice hω hg h j hj,show hn (0:Matrix α α ℂ)=0 by simp [hn]]
  simp

lemma neutral_top (hr : ρ₀ ⬝ᵥ ω = 0) (h : degree A s x * W = 0) :
    quadratic A (zeroMetric B x) * W = ((s^2*(x ⬝ᵥ x):ℝ):ℂ) • W := by
  have he : ∑ j, D.P j * W = W := by rw [← Finset.sum_mul,D.total,Matrix.one_mul]
  rw [← he,Finset.mul_sum,Finset.smul_sum]
  refine sum_congr rfl fun j _ => ?_
  by_cases hj : (D.level j:ℝ) = 0
  · have hj' : D.level j = 0 := by exact_mod_cast hj
    have hh (i : I) : D.m j i = 0 := (sum_eq_zero_iff_of_nonneg
      (fun i _ => Nat.zero_le (D.m j i))).mp hj' i (mem_univ _)
    rw [← Matrix.mul_assoc,D.metric,smul_mul_assoc,branchWeight,weight_norm hg hr,hω]
    simp [hh,LongRoots.lower]
  rw [D.fixed_slice hω hg (k:=0) (by rw [h,Complex.ofReal_zero,zero_smul]) j hj,
    Matrix.mul_zero,smul_zero]

end LeviBranch

end Casimir

end Kpz.ThermalRegister
