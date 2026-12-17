import Kpz.ThermalRegister.FrameDerivative

/-!
# Defect at degree zero

On the highest line the centered norm is the probability mass
off that line. It is bounded by the first degree moment.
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

include hl in
lemma frame_centered_crude (W : Matrix α α ℂ) :
    ip W (defect (A:=A) Sec i H * W) ≤ 4 * intensity (A:=A) Sec i * hn W^2 := by
  have hm (Y : Matrix α α ℂ) : ‖pairing H Y‖^2 ≤ hn (Y*H)^2 := by
    have hu := projection_left hl.herm hl.idem (Y*H)
    rw [← Matrix.mul_assoc,hl.compress,hn_smul,mul_pow,hl.norm,mul_one] at hu
    rw [pairing,hl.herm]
    exact hu
  have hu := sum_le_sum (s:=univ) fun p _ => hm (Sec.P i (unit p))
  rw [mass_line Sec i hl] at hu
  rw [← defect_energy]
  simp only [centered,sub_mul,smul_mul_assoc,Matrix.one_mul]
  refine (sum_le_sum fun p _ => hn_sub _ _).trans ?_
  simp only [hn_smul,mul_pow,sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul]
  rw [frame_energy,frame_unital,smul_mul_assoc,Matrix.one_mul,ip_scale',ip_self]
  linarith only [mul_le_mul_of_nonneg_right hu (sq_nonneg (hn W))]

include D hω hg hl ht he ha in
lemma frame_centered_top : ip H (defect (A:=A) Sec i H * H) ≤
    intensity (A:=A) Sec i * meanDegree A s x (e i) := by
  rw [← degree_mean he ha i hl,← defect_energy]
  refine sum_le_sum fun p _ => ?_
  rw [centered,sub_mul,smul_mul_assoc,Matrix.one_mul,pairing,hl.herm,← hl.compress,
    Matrix.mul_assoc]
  exact D.grade_gap hω hg ht hl.herm (D.top hω hg hl) _

include D hω hg hl ht he ha in
lemma defect_base (W : Matrix α α ℂ) (hn : W ≠ 0) (hw : degree A s x * W = 0)
    (hW : defect (A:=A) Sec i H * W = (c:ℂ) • W) :
    c ≤ intensity (A:=A) Sec i * meanDegree A s x (e i) := by
  let M := defect (A:=A) Sec i H
  have h₁ : degree A s x * (M * H) = 0 := by
    rw [← Matrix.mul_assoc,(defect_commutes Sec i H hl.herm (D.top hω hg hl)).eq,
      Matrix.mul_assoc,D.top hω hg hl,Matrix.mul_zero]
  have hz : M*H = trace (H*M) • H := by
    rw [← hl.compress,Matrix.mul_assoc,ht _ h₁]
  have hh : trace (H*M) = (c:ℂ) := by
    apply smul_left_injective ℂ hn
    dsimp only
    rw [← hW]
    conv_lhs => rhs; rw [← ht W hw]
    rw [← smul_mul_assoc,← hz,Matrix.mul_assoc,ht W hw]
  rw [hh] at hz
  have hu := frame_centered_top D hω hg hl i he ha ht
  rw [hz,ip_scale',ip_self,hl.norm,mul_one] at hu
  exact hu

end Casimir

end Kpz.ThermalRegister
