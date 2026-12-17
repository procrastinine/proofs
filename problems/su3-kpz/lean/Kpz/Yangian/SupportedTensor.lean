import Kpz.Yangian.SupportedMixed

/-!
# The symmetric product of the degree-one lowering space

On the highest vector, multiplying two degree-one lowerings defines
a linear map from the symmetric square. Its kernel is stable under
all raising operators of degree zero.
-/

noncomputable section
set_option linter.unusedSectionVars false

open Matrix Finset Kpz.LaxFamily Kpz.Yangian
open scoped Kronecker ComplexConjugate

namespace Kpz.Yangian.SimpleRoots

variable {N d r : ℕ} {G : LieAlg N} {V : Rep G (Fin d)}

open Kpz.ThermalCurrent

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
    {R : RootBasis V I J} {D : SimpleRoots R K} {ρ ν : I → ℝ}
    {v : One d} {x : Matrix (Fin d) Unit ℂ}
    {f : K → ℕ} {a b c γ : J} {i j : K}
namespace SymmetricSquare

variable {T : J → J → ℂ} {z : J}

def evaluate (R : RootBasis V I J) (v : One d) (T : J → J → ℂ) : One d :=
  ∑ a, ∑ b, T a b • (R.F a * (R.F b * v))

def move (R : RootBasis V I J) (z : J) (T : J → J → ℂ) (a b : J) : ℂ :=
  (∑ k, (R.N z a k:ℂ) * T k b) + ∑ k, (R.N z b k:ℂ) * T a k

structure Supported (D : SimpleRoots R K) (f : K → ℕ) (T : J → J → ℂ) : Prop where
  symm : ∀ a b, T a b = T b a
  degree : ∀ a b, T a b ≠ 0 → D.degree f a = 1

lemma Supported.both (h : Supported D f T) (ht : T a b ≠ 0) :
    D.degree f a = 1 ∧ D.degree f b = 1 :=
  ⟨h.degree a b ht,h.degree b a (by rw [h.symm b a]; exact ht)⟩

lemma Supported.move_supported (h : Supported D f T) (hz : D.degree f z = 0) :
    Supported D f (move R z T) := by
  constructor
  · intro a b
    rw [SymmetricSquare.move,SymmetricSquare.move,add_comm]
    congr 1
    · exact Finset.sum_congr rfl fun k _ => by rw [h.symm a k]
    exact Finset.sum_congr rfl fun k _ => by rw [h.symm k b]
  intro a b hn
  by_contra ha
  apply hn
  rw [SymmetricSquare.move]
  have h₁ (k : J) : (R.N z a k:ℂ) * T k b = 0 := by
    by_cases hk : T k b = 0
    · rw [hk,mul_zero]
    have he : R.N z a k = 0 := by
      by_contra he
      have := h.degree _ _ hk
      have := D.degree_add f he
      omega
    rw [he,Complex.ofReal_zero,zero_mul]
  have h₂ (k : J) : T a k = 0 := by
    by_contra hk
    exact ha (h.degree _ _ hk)
  simp only [h₁,h₂,mul_zero,Finset.sum_const_zero,add_zero]

lemma action_lower (hz : D.degree f z = 0) (ha : D.degree f a = 1) :
    adM (R.E z) (R.F a) = -(∑ k, (R.N z k a:ℂ) • R.F k) := by
  have he (k : J) : R.N a k z = 0 := by
    by_contra hn
    have := D.degree_add f hn
    omega
  have hne : a ≠ z := fun e => by rw [e,hz] at ha; omega
  rw [ad_skew,RootBrackets.F,R.mixed a z hne]
  simp only [he,Complex.ofReal_zero,zero_smul,zero_add,RootBrackets.F]

lemma action_pair (H : D.HighestWeight f v) (hz : D.degree f z = 0)
    (ha : D.degree f a = 1) (hb : D.degree f b = 1) :
    R.E z * (R.F a * (R.F b * v)) =
    -(∑ k, (R.N z k a:ℂ) • (R.F k * (R.F b * v))) -
      ∑ k, (R.N z k b:ℂ) • (R.F a * (R.F k * v)) := by
  have h₁ := action_lower hz ha
  have h₂ := action_lower hz hb
  rw [ad_apply,sub_eq_iff_eq_add] at h₁ h₂
  rw [← mul_assoc,h₁,add_mul,mul_assoc,← mul_assoc (R.E z) (R.F b),h₂,add_mul,
    mul_assoc,H.annihilated,mul_zero,add_zero,neg_mul,neg_mul,mul_neg,sub_eq_add_neg]
  simp only [Finset.sum_mul,Finset.mul_sum,smul_mul_assoc,mul_smul_comm]

lemma moved_evaluation (R : RootBasis V I J) (z : J) (T : J → J → ℂ) (v : One d) :
    evaluate R v (move R z T) =
      (∑ a, ∑ b, T a b • ∑ k, (R.N z k a:ℂ) • (R.F k * (R.F b * v))) +
      ∑ a, ∑ b, T a b • ∑ k, (R.N z k b:ℂ) • (R.F a * (R.F k * v)) := by
  simp only [evaluate,move,add_smul,Finset.sum_add_distrib,Finset.sum_smul,
    Finset.smul_sum,smul_smul]
  refine congrArg₂ (·+·) ?_ ?_
  · conv_lhs => arg 2; ext k; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun k _ => by rw [mul_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun k _ => by rw [mul_comm]

lemma Supported.stable (h : Supported D f T) (H : D.HighestWeight f v)
    (hz : D.degree f z = 0) (ht : evaluate R v T = 0) : evaluate R v (move R z T) = 0 := by
  rw [moved_evaluation,← Finset.sum_add_distrib]
  have he := congrArg (fun X => -(R.E z * X)) ht
  rw [mul_zero,neg_zero] at he
  rw [← he,evaluate,Finset.mul_sum,← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_add_distrib,Finset.mul_sum,← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases hb : T a b = 0
  · simp [hb]
  obtain ⟨ha,hb⟩ := h.both hb
  rw [mul_smul_comm,action_pair H hz ha hb,smul_sub,smul_neg]
  abel

end SymmetricSquare

end Kpz.Yangian.SimpleRoots

