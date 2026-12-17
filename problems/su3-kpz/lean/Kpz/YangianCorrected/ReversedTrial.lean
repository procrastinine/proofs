import Kpz.YangianCorrected.ShorterQuotient

/-!
# The quotient at the opposite end

Reversing multiplication exchanges the two locality estimates. This
keeps their numerical constants identical for every matrix dimension.
-/

noncomputable section
namespace Kpz.Yangian.Corrected.Symmetric.Trial
open MulOpposite Finset PowerSeries Ring

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    {ι : Type*} [DecidableEq ι] {p s : ℕ} {b : ℝ}

def opposite (M : PowerSeries A) : PowerSeries Aᵐᵒᵖ :=
  PowerSeries.mk fun i => op (coeff i M)

omit [NormedAlgebra ℂ A] in
lemma opposite_mul (M N : PowerSeries A) :
    opposite (M*N) = opposite N * opposite M := by
  ext n
  simp only [opposite,coeff_mk,coeff_mul,Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  rw [show (op : A → Aᵐᵒᵖ) = opAddEquiv by rfl,map_sum]
  conv_rhs => rw [← sum_range_reflect]
  refine sum_congr rfl fun i hi => ?_
  rw [Nat.succ_sub_one,Nat.sub_sub_self (Nat.le_of_lt_succ (mem_range.mp hi))]
  rfl

def reversed (X : Trial A ι p s b) : Trial Aᵐᵒᵖ ι p s b where
  value v z := op (X.value v z)
  expansion v := opposite (X.expansion v)
  close := X.close
  vertical v hw := (opContinuousLinearEquiv ℂ (M:=A)).differentiable.comp_differentiableOn
    (X.vertical v hw)
  horizontal v hv z hz i := (opContinuousLinearEquiv ℂ (M:=A)).differentiable.comp_differentiableOn
    (X.horizontal v hv z hz i)
  jet v := (X.jet v).map (opContinuousLinearEquiv ℂ (M:=A)).toContinuousLinearMap

variable [CompleteSpace A] [NormOneClass A]

omit [NormedAlgebra ℂ A] in
lemma opposite_inverse {Y : A} (hy : ‖Y - 1‖ ≤ 1/2) :
    inverse (op Y) = op (inverse Y) := by
  have hk : ‖op Y - 1‖ ≤ 1/2 := hy
  have hv : op Y * op (inverse Y) = 1 := by
    rw [← op_mul,inverse_mul_cancel _ (near_inverse hy).1,op_one]
  rw [← mul_one (inverse _),← hv,← mul_assoc,
    inverse_mul_cancel _ (near_inverse hk).1,one_mul]

def CommonRight (X Y X' Y' : Trial A ι p s b) (v : ι → ℂ) : Prop :=
  ∃ U V W W' : Trial A ι p s b,
    X.expansion v = W.expansion v * U.expansion v ∧
    Y.expansion v = W.expansion v * V.expansion v ∧
    X'.expansion v = W'.expansion v * U.expansion v ∧
    Y'.expansion v = W'.expansion v * V.expansion v

theorem shorter_left {X Y X' Y' : Trial A ι p s b} {z : ℂ} {v : ι → ℂ}
    (hb : 0 < b) (hs : 1 < s) (S : Finset ι) (hc : S.card = 2*p)
    (hz : ‖z‖ ≤ b/2) (hcut : ∀ w, (∀ i, ‖w i‖ ≤ Real.sqrt s) →
      ∀ i ∈ S, w i = 0 → CommonRight X Y X' Y' w)
    (hv : ∀ i, ‖v i‖ ≤ 1) :
    ‖inverse (Y.value v z) * X.value v z - inverse (Y'.value v z) * X'.value v z‖
      ≤ (8 + 480 * p) / (s:ℝ)^p := by
  have h : ∀ w, (∀ i, ‖w i‖ ≤ Real.sqrt s) → ∀ i ∈ S, w i = 0 →
      Common X.reversed Y.reversed X'.reversed Y'.reversed w := by
    intro w hw i hi he
    obtain ⟨U,V,W,W',h₁,h₂,h₃,h₄⟩ := hcut w hw i hi he
    exact ⟨U.reversed,V.reversed,W.reversed,W'.reversed,by
      simp only [reversed,h₁,h₂,h₃,h₄,opposite_mul,and_self]⟩
  have hv' (i) : ‖v i‖ ≤ Real.sqrt s := (hv i).trans (Real.one_le_sqrt.mpr (by exact_mod_cast hs.le))
  have hh := shorter hb hs S hc hz h hv
  simp only [reversed,opposite_inverse (Y.close v hv' z (by linarith)),
    opposite_inverse (Y'.close v hv' z (by linarith))] at hh
  exact hh

end Kpz.Yangian.Corrected.Symmetric.Trial

