import Kpz.ThermalRegister.FrameStep

/-!
# Uniform control of centered sector operators

For a sector of Casimir e the summed squared deviation on degree
k is at most a fixed multiple of e(k+1)/s times the mass of the
frame. The estimate has no restriction on e or on the multiplicity
of a grade in the product with the physical site.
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
  (hr : ρ₀ ⬝ᵥ ω = 0) (hl : WeightLine A s x H)

variable (i : Fin (Sec.k+1))
  (he : ∀ i X, A.cas (Sec.P i X) = (e i:ℂ) • Sec.P i X)
  (ha : 0 < N*A.cT) (ht : ∀ X, degree A s x * X = 0 → H * X = X)
  (hs : 0 < s) (hs' : 4*leviRadius Γ ρ₀ ≤ s) (hc : (x ⬝ᵥ x)*s^2 ≤ N*A.cT)

include ha hs hc in
lemma mean_scaled {r : ℝ} (hr : 0 ≤ r) : s * meanDegree A s x r ≤ r := by
  rw [meanDegree,← mul_assoc,← mul_div_assoc]
  apply (div_le_iff₀ (by positivity : 0 < 2*(N*A.cT))).mpr
  linarith only [mul_le_mul_of_nonneg_right hc hr, mul_nonneg ha.le hr]

include D hω hg hb hw hr hl he ha ht hs hs' hc

theorem centered_grade (hi : 1 ≤ e i) (t : ℕ) (U : Matrix α α ℂ)
    (hu : degree A s x * U = (t:ℂ) • U) :
    s * ip U (defect (A:=A) Sec i H * U) ≤
      2*slope N*(e i*intensity (A:=A) Sec i)*((t:ℝ)+1)*hn U^2 := by
  induction t generalizing U with
  | zero =>
    have hv := D.top hω hg hl
    rw [Nat.cast_zero] at hu
    rw [Nat.cast_zero,zero_add,mul_one]
    rw [mul_comm s,← le_div_iff₀ hs,← div_mul_eq_mul_div]
    apply on_eigenvectors (k:=0) (degree_herm A s x) (defect_herm _ _ _)
      (defect_commutes Sec i H hl.herm hv) _ (by rw [hu,Complex.ofReal_zero])
    intro W r hn hd he'
    rw [Complex.ofReal_zero,zero_smul] at hd
    apply (le_div_iff₀ hs).mpr
    have hz := defect_base D hω hg hl i he ha ht W hn hd he'
    have hp := intensity_pos (A:=A) Sec i
    have hh := mean_scaled ha hs hc (eigen_nonneg he i)
    have hl' := mul_le_mul_of_nonneg_right (slope_bound N)
      (mul_nonneg (eigen_nonneg he i) hp.le)
    linarith only [mul_le_mul_of_nonneg_left hz hs.le,
      mul_le_mul_of_nonneg_left hh hp.le, hl', mul_nonneg (eigen_nonneg he i) hp.le]
  | succ t ih =>
    rw [Nat.cast_succ] at hu ⊢
    have h₁ : 1 ≤ (t:ℝ)+1 := by linarith [Nat.cast_nonneg (α:=ℝ) t]
    by_cases hq : 4*((t:ℝ)+1) ≤ s
    · rw [mul_comm s,← le_div_iff₀ hs,← div_mul_eq_mul_div]
      apply on_eigenvectors (k:=(t:ℝ)+1) (degree_herm A s x) (defect_herm _ _ _)
        (defect_commutes Sec i H hl.herm (D.top hω hg hl)) _
        (by rw [hu,Complex.ofReal_add,Complex.ofReal_natCast,Complex.ofReal_one])
      intro W r hn hd he'
      rw [le_div_iff₀ hs,mul_comm r s]
      apply slice_step hw i he ha hl.herm hs (by linarith [slope_bound N])
        (by unfold slope; linarith) h₁ hn he'
        (D.raising_lower hω hg hb hw hr hl hd (by linarith) hq hs')
      exact fun a => ih _ (by
        simpa only [add_sub_cancel_right,Complex.ofReal_natCast] using up_degree hb hw hd a)
    have h₂ : 4*s ≤ 2*slope N*e i*((t:ℝ)+1+1) := by
      have h₃ : 16 ≤ 2*slope N*e i := by nlinarith [slope_bound N]
      linarith only [h₃,mul_le_mul_of_nonneg_right h₃
        (by linarith : 0 ≤ (t:ℝ)+1+1),not_le.mp hq]
    apply (mul_le_mul_of_nonneg_left (frame_centered_crude hl i U) hs.le).trans
    have hp := intensity_pos (A:=A) Sec i
    linarith only [mul_le_mul_of_nonneg_right h₂ (mul_nonneg hp.le (sq_nonneg (hn U)))]

theorem centered_estimate (hi : 1 ≤ e i) (U : Matrix α α ℂ) :
    s * (∑ p, hn (centered (A:=A) Sec i H p * U)^2) ≤
      2*slope N*(e i*intensity (A:=A) Sec i) *
        (ip U (degree A s x * U) + hn U^2) := by
  rw [defect_energy,mul_comm s,← le_div_iff₀ hs,← div_mul_eq_mul_div]
  apply D.grade_sum hω hg (defect_commutes Sec i H hl.herm (D.top hω hg hl))
  intro t W hW
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ hs,mul_comm _ s]
  exact centered_grade D hω hg hb hw hr hl i he ha ht hs hs' hc hi t W hW

end Casimir

end Kpz.ThermalRegister
