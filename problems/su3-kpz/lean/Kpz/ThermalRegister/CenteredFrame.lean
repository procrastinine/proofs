import Kpz.ThermalRegister.SliceEstimate
import Kpz.ThermalRegister.DualSectors

/-!
# Centering a sector frame at the highest line

Subtract the mean of each operator on the chosen line. The sum of
the resulting squared operators is Hermitian and commutes with
the degree. Taking adjoints of the entire frame leaves it unchanged.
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

variable {s : ℝ} {x : Fin N → ℝ} {p : One N}

variable (Sec) (i : Fin (Sec.k+1)) (H : Matrix α α ℂ)

def centered (p : α × α) :=
  Sec.P i (unit p) - pairing H (Sec.P i (unit p)) • (1:Matrix α α ℂ)

def defect :=
  ∑ p, (centered (A:=A) Sec i H p)ᴴ * centered (A:=A) Sec i H p

lemma defect_herm : (defect (A:=A) Sec i H)ᴴ = defect (A:=A) Sec i H := by
  simp [defect,conjTranspose_sum]

lemma defect_energy (W : Matrix α α ℂ) :
    ∑ p, hn (centered (A:=A) Sec i H p * W)^2 =
      ip W (defect (A:=A) Sec i H * W) := frame_energy _ _

lemma frame_unital :
    ∑ p, (Sec.P i (unit p))ᴴ * Sec.P i (unit p) =
      (intensity (A:=A) Sec i:ℂ) • 1 := by
  simpa only [frame_apply,Matrix.mul_one] using frame_one (A:=A) Sec i

lemma frame_unital_star :
    ∑ p, Sec.P i (unit p) * (Sec.P i (unit p))ᴴ =
      (intensity (A:=A) Sec i:ℂ) • 1 := by
  let j := DualSectors.perm (A:=A) Sec i
  have he : intensity (A:=A) Sec j = intensity (A:=A) Sec i := by
    rw [intensity,intensity,DualSectors.perm_dim]
  rw [← he,← frame_unital]
  refine Fintype.sum_equiv (Equiv.prodComm α α) _ _ fun p => ?_
  rw [Equiv.prodComm_apply,← unit_star,DualSectors.perm_star,conjTranspose_conjTranspose]

lemma frame_mean :
    ∑ p, star (pairing H (Sec.P i (unit p))) • Sec.P i (unit p) = Sec.P i H := by
  conv_rhs => rw [← Sec.P_idem i H,frame_resolution]
  exact sum_congr rfl fun p _ => by rw [pairing_swap,pairing_proj A]

lemma frame_mean_star :
    ∑ p, pairing H (Sec.P i (unit p)) • (Sec.P i (unit p))ᴴ = (Sec.P i H)ᴴ := by
  simpa only [conjTranspose_sum,conjTranspose_smul,star_star] using
    congrArg Matrix.conjTranspose (frame_mean (A:=A) Sec i H)

lemma defect_expand :
    defect (A:=A) Sec i H =
      (intensity (A:=A) Sec i:ℂ) • 1 - (Sec.P i H)ᴴ - Sec.P i H +
      (∑ p, star (pairing H (Sec.P i (unit p))) * pairing H (Sec.P i (unit p))) • 1 := by
  simp only [defect,centered,conjTranspose_sub,conjTranspose_smul,conjTranspose_one,
    sub_mul,mul_sub,smul_mul_assoc,mul_smul_comm,Matrix.one_mul,Matrix.mul_one,smul_sub,smul_smul,
    sum_sub_distrib,frame_unital,frame_mean,frame_mean_star,Finset.sum_smul]
  simp only [mul_comm (pairing _ _) (star _)]
  abel

lemma defect_star :
    ∑ p, centered (A:=A) Sec i H p * (centered (A:=A) Sec i H p)ᴴ =
      defect (A:=A) Sec i H := by
  rw [defect_expand]
  simp only [centered,conjTranspose_sub,conjTranspose_smul,conjTranspose_one,
    sub_mul,mul_sub,smul_mul_assoc,mul_smul_comm,Matrix.one_mul,Matrix.mul_one,smul_sub,smul_smul,
    sum_sub_distrib,frame_unital_star,frame_mean,frame_mean_star,Finset.sum_smul]
  abel

lemma defect_commutes (hh : Hᴴ=H) (ht : degree A s x * H=0) :
    Commute (degree A s x) (defect (A:=A) Sec i H) := by
  have ht' := congrArg Matrix.conjTranspose ht
  rw [conjTranspose_mul,hh,degree_herm,conjTranspose_zero] at ht'
  have he (Y : Matrix α α ℂ) : adM (degree A s x) Y =
      -∑ a, (x a:ℂ) • adM (A.T a) Y := by
    simp only [degree,ad_apply,sub_mul,mul_sub,smul_mul_assoc,mul_smul_comm,Matrix.one_mul,
      Matrix.mul_one,Rep.act,Finset.sum_mul,Finset.mul_sum,smul_sub,sum_sub_distrib]
    abel
  have hp : Commute (degree A s x) (Sec.P i H) := by
    have h₁ : adM (degree A s x) (Sec.P i H) = Sec.P i (adM (degree A s x) H) := by
      simp only [he,map_neg,map_sum,map_smul,Sec.P_adM]
    rw [ad_apply,ad_apply,ht,ht',sub_self,map_zero] at h₁
    exact sub_eq_zero.mp h₁
  have hp' : Commute (degree A s x) (Sec.P i H)ᴴ := by
    change _ * _ = _ * _
    simpa only [conjTranspose_mul,degree_herm] using congrArg Matrix.conjTranspose hp.symm.eq
  rw [defect_expand]
  exact ((((Commute.one_right _).smul_right _).sub_right hp').sub_right hp).add_right
    ((Commute.one_right _).smul_right _)

end Casimir

end Kpz.ThermalRegister
