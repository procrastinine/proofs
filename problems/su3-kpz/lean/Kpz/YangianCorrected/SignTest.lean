import Kpz.YangianCorrected.SignFrame

/-!
# Tests on a single copy of the registers

A test supported on the first copy still controls the products of pairs
of entries of the enlarged rotor. Its trace pairing selects one half of
the original trace, because normalized trace averages over both copies.
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.Yangian Kpz.ThermalVertex Kpz.ThermalCurrent Kpz.ThermalCurrent.Laurent
open Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Kpz.Profile
open Kpz.Profile.Scatter (hs_smul hs_mul_left hs_mul_right hs_adjoint hs_sub)
open scoped Matrix.Norms.L2Operator Kronecker IsMulCommutative
namespace Kpz.Yangian.Corrected
open Fundamental Strings
attribute [local instance 100] LieRing.ofAssociativeRing

namespace Copies
variable {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]

def pair (F H : Mat α) : PairM α (Fin 2) := flatten !![F,0;0,H]

theorem pair_mul (A B F H : Mat α) : pair A B*pair F H = pair (A*F) (B*H) := by
  rw [pair,pair,pair,← map_mul]
  congr 1
  ext1 i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two]

theorem pair_lie (A F H : Mat α) :
    ⁅auxHom α (Fin 2) A,pair F H⁆ = pair ⁅A,F⁆ ⁅A,H⁆ := by
  have hh : auxHom α (Fin 2) A = pair A A := (flatten_scalar A).symm
  rw [hh,Ring.lie_def,pair_mul,pair_mul,Ring.lie_def,Ring.lie_def,pair,pair,pair,← map_sub]
  congr 1
  ext1 i j
  fin_cases i <;> fin_cases j <;> simp

theorem pair_trace (A B : Mat α) :
    ntr (pair A B) = (2:ℂ)⁻¹*(ntr A+ntr B) := by
  rw [blocks_ntr,Fin.sum_univ_two,Fintype.card_fin,Nat.cast_ofNat]
  rfl

theorem pair_hs (A B : Mat α) : normalizedHS (pair A B) ≤ normalizedHS A+normalizedHS B := by
  have ha := normalizedHS_nonneg A
  have hb := normalizedHS_nonneg B
  refine le_of_sq_le_sq ?_ (add_nonneg ha hb)
  have hz : normalizedHS (0 : Mat α) = 0 := by simp [normalizedHS,hn]
  rw [pair,Rotor.hs_flatten]
  simp [Fin.sum_univ_two,hz]
  nlinarith [mul_nonneg ha hb]

theorem first_hs (A B : Mat α) : normalizedHS A ≤ 2*normalizedHS (pair A B) := by
  have h : blocks (pair A B) 0 0 = A := rfl
  have h₁ := blocks_hs (pair A B) 0 0
  rw [h,Fintype.card_fin,Nat.cast_ofNat] at h₁
  exact h₁.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩)
    (normalizedHS_nonneg _))

theorem restriction (F H A : Mat α) :
    normalizedHS ⁅A,F⁆ ≤ 2*normalizedHS ⁅auxHom α (Fin 2) A,pair F H⁆ := by
  rw [pair_lie]
  exact first_hs _ _

theorem test_hs (A : Mat α) : normalizedHS (pair A 0) ≤ normalizedHS A := by
  have h : normalizedHS (0 : Mat α) = 0 := by simp [normalizedHS,hn]
  simpa only [h,add_zero] using pair_hs A 0

theorem trace_test (F H A Q : Mat α) :
    ‖ntr (⁅A,F⁆*Q)‖ = 2*‖ntr (⁅auxHom α (Fin 2) A,pair F H⁆*pair Q 0)‖ := by
  rw [pair_lie,pair_mul,mul_zero,pair_trace,show ntr (0:Mat α) = 0 by simp [ntr],add_zero,
    norm_mul,norm_inv,Complex.norm_ofNat]
  ring

variable {K : ℝ} {h : ℕ} {b : Bool}

def probe (x : Probe K h) (H : Mat x.α) : Probe K h :=
  ⟨x.α × Fin 2,x.δ,x.pos,x.small,x.G.doubled x.pos.le,pair x.F H⟩

theorem test {x : Probe K h} {q : ℝ} {Q : Mat x.α} (hq : x.Test b Q q) (H : Mat x.α) :
    (probe x H).Test b (pair Q 0) q := by
  refine ⟨(test_hs _).trans hq.size,fun i j k l => ?_⟩
  change normalizedHS ⁅(x.G.doubled x.pos.le).at' 0 i j*(x.G.doubled x.pos.le).at' 0 k l,pair Q 0⁆ ≤ 4*(x.slope b*q)
  rw [Rotor.doubled_at,Rotor.doubled_at,← mul_kronecker_mul,Rotor.flip_sq,← auxHom_apply,pair_lie]
  simp only [Ring.lie_def,mul_zero,zero_mul,sub_zero]
  exact (test_hs _).trans (hq.regular i j k l)

end Copies
end Kpz.Yangian.Corrected
