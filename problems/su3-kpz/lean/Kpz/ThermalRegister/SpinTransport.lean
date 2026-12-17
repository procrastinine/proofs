import Kpz.ThermalRegister.SpinMixed

/-!
# Transport of the register derivative through the gate

Total-spin symmetry identifies the change of the register derivative
with a commutator by a rotated site generator. Conjugation preserves
the Hilbert--Schmidt pairing, also with the mixed Casimir inserted.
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

def push (R : Gate α d) : Module.End ℂ (PairM α (Fin d)) :=
  LinearMap.mulLeft ℂ R.R ∘ₗ LinearMap.mulRight ℂ R.Rᴴ

lemma push_apply (R : Gate α d) (Y : PairM α (Fin d)) :
    push R Y = R.R * Y * R.Rᴴ := by simp [push,Matrix.mul_assoc]

lemma push_mul (R : Gate α d) (X Y : PairM α (Fin d)) :
    push R (X*Y) = push R X * push R Y := by
  simp only [push_apply,Matrix.mul_assoc]
  rw [← Matrix.mul_assoc R.Rᴴ R.R,R.unit_left,Matrix.one_mul]

lemma push_star (R : Gate α d) (Y : PairM α (Fin d)) : (push R Y)ᴴ = push R Yᴴ := by
  rw [push_apply,push_apply,conjTranspose_mul,conjTranspose_mul,
    conjTranspose_conjTranspose,Matrix.mul_assoc]

lemma push_fix {Y : PairM α (Fin d)} (h : Commute R.R Y) : push R Y = Y := by
  rw [push_apply,h.eq,Matrix.mul_assoc,R.unit_right,Matrix.mul_one]

lemma push_ad (R : Gate α d) (X Y : PairM α (Fin d)) :
    push R (adM X Y) = adM (push R X) (push R Y) := by
  rw [ad_apply,map_sub,push_mul,push_mul,ad_apply]

lemma push_vcj (R : Gate α d) (Y : Matrix α α ℂ) :
    push R (vcj R.R Y) = auxHom α _ Y := by
  rw [push_apply,vcj_apply,auxHom_apply]
  simp only [Matrix.mul_assoc]
  rw [R.unit_right,Matrix.mul_one,← Matrix.mul_assoc,R.unit_right,Matrix.one_mul]

lemma push_ip (R : Gate α d) (X Y : PairM α (Fin d)) :
    ip (push R X) (push R Y) = ip X Y := by
  rw [ip,ip,pairing,pairing,push_star,← push_mul,push_apply,Matrix.trace_mul_comm,
    ← Matrix.mul_assoc,R.unit_left,Matrix.one_mul]

lemma push_hn (R : Gate α d) (X : PairM α (Fin d)) : hn (push R X) = hn X := by
  apply (pow_left_inj₀ (hn_nonneg _) (hn_nonneg _) two_ne_zero).mp
  rw [← ip_self,← ip_self,push_ip]

lemma push_commutes (hr : Rotates R A S.V) (b : Fin N) :
    push R (siteL A b) + push R (siteR S.V b) = siteL A b + siteR S.V b := by
  rw [← map_add]
  exact push_fix (hr b)

def moved (R : Gate α d) (V : Rep S.𝔤 (Fin d)) (b : Fin N) := push R (siteR V b)

def current (A : Rep S.𝔤 α) (Y : Matrix α α ℂ) (b : Fin N) :=
  auxHom α (Fin d) (adM (A.T b) Y)

def change (R : Gate α d) (V : Rep S.𝔤 (Fin d)) (Y : Matrix α α ℂ) (b : Fin N) :=
  adM (moved R V b) (auxHom α _ Y)

lemma push_gradient (hr : Rotates R A S.V) (Y : Matrix α α ℂ) (b : Fin N) :
    push R (adM (siteL A b) (vcj R.R Y)) = current A Y b - change R S.V Y b := by
  have he := eq_sub_of_add_eq (push_commutes hr b)
  rw [push_ad, push_vcj, he, current, change, moved]
  have h₁ : adM (siteL A b + siteR S.V b) (auxHom α _ Y) =
      auxHom α _ (adM (A.T b) Y) := by
    simp only [siteL, siteR, ad_apply, add_mul,mul_add,auxHom_apply,← mul_kronecker_mul,
      Matrix.one_mul, Matrix.mul_one, sub_kron]
    abel
  rw [← h₁]
  simp only [ad_apply,sub_mul,mul_sub]
  abel

lemma current_norm [Nonempty α] [NeZero d] (A : Rep S.𝔤 α) (Y : Matrix α α ℂ) (hy : A.cas Y = (c:ℂ) • Y) :
    ∑ b, hn (current A Y b)^2 = c * ((d:ℝ) * hn Y^2) := by
  simp only [current,hn_aux,Fintype.card_fin,← Finset.mul_sum,sum_inner A Y hy]
  ring

lemma current_gradient (A : Rep S.𝔤 α) (Y : Matrix α α ℂ) :
    ∑ b, current A Y b * siteR S.V b = adM (Xof A) (auxHom α _ Y) := by
  rw [ad_apply,auxHom_apply,comm_Xof_kron_one]
  simp only [current,siteR,auxHom_apply,← mul_kronecker_mul,Matrix.mul_one,Matrix.one_mul,
    ad_apply]

variable [Nonempty α] [NeZero d]

lemma pull_weight (hX : Commute R.R (Xof A)) (Y : Matrix α α ℂ) :
    push R (Xof A * vcj R.R Y) = Xof A * auxHom α _ Y := by
  rw [push_mul,push_fix hX,push_vcj]

lemma weighted_zero (hX : Commute R.R (Xof A)) (Y : Matrix α α ℂ) :
    ip (Xof A * vcj R.R Y) (vcj R.R Y) = 0 := by
  rw [← push_ip R,pull_weight hX,push_vcj,pair_zero]

lemma weighted_norm (hX : Commute R.R (Xof A)) (Y : Matrix α α ℂ) :
    hn (Xof A * vcj R.R Y)^2 = S.V.cT * (N*A.cT) * ((d:ℝ)*hn Y^2) := by
  rw [← push_hn R,pull_weight hX,pair_product]

end Casimir

end Kpz.ThermalRegister
