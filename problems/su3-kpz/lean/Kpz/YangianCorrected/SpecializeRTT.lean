import Kpz.YangianCorrected.CoefficientRTT
import Kpz.YangianCorrected.JetFusion

/-!
# Specializing the two formal parameters

The coefficient relation is bilinear in two consecutive coefficients
of each series. We can substitute any two inverse rapidities with zero
constant term, even if their first derivatives coincide.
-/

noncomputable section
namespace Kpz.Yangian.Corrected.Fundamental
open Finset PowerSeries
variable {A : Type*} [Ring A]

def BilinearRTT (P a a' b b' : A) : Prop :=
  a*b' - a'*b - (a*b)*P = b'*a - b*a' - P*(b*a)

variable {P a a' b b' : A}

theorem BilinearRTT.sum_left {ι : Type*} {s : Finset ι} {x y : ι → A}
    (h : ∀ i ∈ s, BilinearRTT P (x i) (y i) b b') :
    BilinearRTT P (∑ i ∈ s, x i) (∑ i ∈ s, y i) b b' := by
  simp only [BilinearRTT,sum_mul,mul_sum,← sum_sub_distrib]
  exact sum_congr rfl h

theorem BilinearRTT.sum_right {ι : Type*} {s : Finset ι} {x y : ι → A}
    (h : ∀ i ∈ s, BilinearRTT P a a' (x i) (y i)) :
    BilinearRTT P a a' (∑ i ∈ s, x i) (∑ i ∈ s, y i) := by
  simp only [BilinearRTT,sum_mul,mul_sum,← sum_sub_distrib]
  exact sum_congr rfl h

theorem BilinearRTT.formal {X X' Y Y' : PowerSeries A}
    (h : ∀ i j, BilinearRTT P (coeff i X) (coeff i X') (coeff j Y) (coeff j Y')) :
    BilinearRTT (C P) X X' Y Y' := by
  unfold BilinearRTT
  ext n
  rw [map_sub,map_sub,map_sub,map_sub,coeff_C_mul,coeff_mul_C,
    coeff_mul,coeff_mul,coeff_mul,coeff_mul,coeff_mul,coeff_mul]
  simp only [Nat.sum_antidiagonal_eq_sum_range_succ_mk,sum_mul,mul_sum,← sum_sub_distrib]
  conv_rhs => rw [← sum_range_reflect]
  refine sum_congr rfl fun i hi => ?_
  rw [Nat.succ_sub_one,Nat.sub_sub_self (Nat.le_of_lt_succ (mem_range.mp hi))]
  exact h ..

variable [Algebra ℂ A]

theorem BilinearRTT.smul (h : BilinearRTT P a a' b b') (z w : ℂ) :
    BilinearRTT P (z • a) (z • a') (w • b) (w • b') := by
  unfold BilinearRTT at *
  simp only [smul_mul_assoc,mul_smul_comm,← smul_sub,smul_smul,mul_comm w z,h]

def tail (M : ℕ → A) (n : ℕ) := M (n+1)

def substitute (s : ℕ) (c : ℂ) (M : ℕ → A) : PowerSeries A :=
  PowerSeries.mk fun n => ∑ k ∈ range (n+1),
    (coeff n (Jet.argument s c ^ k) * ((2:ℂ)⁻¹)^k) • M k

theorem substitute_map {B : Type*} [Ring B] [Algebra ℂ B]
    (φ : A →ₐ[ℂ] B) (s : ℕ) (c : ℂ) (M : ℕ → A) :
    substitute s c (φ ∘ M) = PowerSeries.map φ.toRingHom (substitute s c M) := by
  ext n
  simp [substitute,coeff_map,map_sum]

theorem substitute_doublet {E : Type*} [NormedRing E] [NormedAlgebra ℂ E]
    (s : ℕ) (c : ℂ) (M : ℕ → E) :
    substitute s c M = Jet.doublet s c (dilate (2:ℂ)⁻¹ M) := by
  ext n
  simp only [substitute,Jet.doublet,coeff_mk,dilate,smul_smul]

theorem substitute_rtt {M N : ℕ → A}
    (h : ∀ m n, BilinearRTT P (M m) (M (m+1)) (N n) (N (n+1)))
    (s t : ℕ) (c d : ℂ) :
    BilinearRTT (C P) (substitute s c M) (substitute s c (tail M))
      (substitute t d N) (substitute t d (tail N)) := by
  apply BilinearRTT.formal
  intro i j
  simp only [substitute,coeff_mk,tail]
  apply BilinearRTT.sum_left
  intro m _
  apply BilinearRTT.sum_right
  exact fun n _ => (h m n).smul _ _

theorem Solution.substituted {q j : Triple A} {M : ℕ → Block A}
    (hm : Solution q j M) (s t : ℕ) (c d : ℂ) :
    BilinearRTT (C (2*swap))
      (substitute s c (first ∘ M)) (substitute s c (tail (first ∘ M)))
      (substitute t d (other ∘ M)) (substitute t d (tail (other ∘ M))) := by
  apply substitute_rtt
  intro m n
  simp only [BilinearRTT,Function.comp_apply]
  linear_combination (norm := noncomm_ring) hm.rtt m n

end Kpz.Yangian.Corrected.Fundamental
