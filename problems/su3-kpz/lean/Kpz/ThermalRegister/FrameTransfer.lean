import Kpz.ThermalRegister.FrameInteraction

/-!
# A commutator estimate for every sector

The averaged commutator with an arbitrary matrix is bounded
by its spin energy times the sector Casimir divided by the
squared width. The constant depends only on the Lie dimension.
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

variable (j : Fin (Sec.k+1)) (he' : ∀ j, j≠0 → 1 ≤ e j)

include D hω hg hb hw hr hl he ha ht hs hs' hc

lemma frame_sector_bound (hi : 1 ≤ e i) (hj : 1 ≤ e j) (X : Matrix α α ℂ) :
    s^2 * (∑ p, hn (adM (Sec.P i (unit p)) (Sec.P j X))^2) ≤
      16*slope N * e i * intensity (A:=A) Sec i * (e j * hn (Sec.P j X)^2) := by
  obtain ⟨z,hz⟩ := (sector_covariant (A:=A) Sec i).diagonal Sec j
  have he' := centered_commutator D hω hg hb hw hr hl i he ha ht hs hs' hc j hi hj
  rw [frame_double Sec i j H hl.norm hz] at he'
  have ht' := mul_le_mul_of_nonneg_right he' (sq_nonneg (hn (Sec.P j X)))
  rw [frame_ad,hz,ip_complex]
  apply le_of_mul_le_mul_right _ (intensity_pos (A:=A) Sec j)
  linarith only [ht']

include he' in
theorem frame_control (X : Matrix α α ℂ) :
    s^2 * (∑ p, hn (adM (Sec.P i (unit p)) X)^2) ≤
      16*slope N * e i * intensity (A:=A) Sec i * energy A.T X := by
  rw [frame_ad_split,energy_split Sec he,Finset.mul_sum,Finset.mul_sum]
  refine sum_le_sum fun j _ => ?_
  have hi := eigen_nonneg he i
  have hj := eigen_nonneg he j
  have hv := intensity_pos (A:=A) Sec i
  have hb' := slope_bound N
  by_cases h₁ : i=0
  · have hz (p : α × α) : adM (Sec.P i (unit p)) (Sec.P j X) = 0 := by
      rw [h₁,Sec.P_zero_apply,ad_apply,smul_mul_assoc,Matrix.one_mul,mul_smul_comm,
        Matrix.mul_one,sub_self]
    simp only [hz,hn,map_zero,norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
      zero_pow,sum_const_zero,mul_zero]
    positivity
  by_cases h₂ : j=0
  · have hz (p : α × α) : adM (Sec.P i (unit p)) (Sec.P j X) = 0 := by
      rw [h₂,Sec.P_zero_apply,ad_apply,smul_mul_assoc,Matrix.one_mul,mul_smul_comm,
        Matrix.mul_one,sub_self]
    simp only [hz,hn,map_zero,norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
      zero_pow,sum_const_zero,mul_zero]
    positivity
  exact frame_sector_bound D hω hg hb hw hr hl i he ha ht hs hs' hc j (he' i h₁) (he' j h₂) X

end Casimir

end Kpz.ThermalRegister
