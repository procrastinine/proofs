import Kpz.YangianCorrected.SignTest

/-!
# Extending a register observable to two copies

On the extra copy use the average obtained by passing through a
doublet in its first state. Unitarity then writes both off-diagonal
blocks of the commutator with the new rotor in terms of commutators
with products on the original register.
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

theorem flip_lie (F H A : Mat α) :
    normalizedHS ⁅A ⊗ₖ Rotor.flip,pair F H⁆ ≤ normalizedHS (A*H-F*A)+normalizedHS (A*F-H*A) := by
  have h : blocks (A ⊗ₖ Rotor.flip) = !![0,A;A,0] := by
    ext i j a b
    change (A ⊗ₖ Rotor.flip) (a,i) (b,j) = _
    fin_cases i <;> fin_cases j <;> simp [kronecker_apply,Rotor.flip]
  have hp : blocks (pair F H) = !![F,0;0,H] := rfl
  have hz : normalizedHS (0 : Mat α) = 0 := by simp [normalizedHS,hn]
  refine (hs_blocks _).trans ?_
  simp [Ring.lie_def,map_sub,map_mul,h,hp,Fin.sum_univ_two,Matrix.mul_apply,hz]

variable {K : ℝ} {h : ℕ} (x : Probe K h)

def companion : Mat x.α := ∑ m, x.G.at' 0 0 m*x.F*(x.G.at' 0 0 m)ᴴ

theorem companion_size : normalizedHS (companion x) ≤ 2*normalizedHS x.F := by
  refine (Probe.sum_hs _ _).trans ?_
  have hb (m : Fin 2) : normalizedHS (x.G.at' 0 0 m*x.F*(x.G.at' 0 0 m)ᴴ) ≤ normalizedHS x.F := by
    refine (hs_mul_right _ _).trans ((mul_le_of_le_one_right (normalizedHS_nonneg _) ?_).trans ?_)
    · rw [l2_opNorm_conjTranspose]
      exact x.entry_one _ _
    · exact (hs_mul_left _ _).trans (mul_le_of_le_one_left (normalizedHS_nonneg _) (x.entry_one _ _))
  rw [Fin.sum_univ_two,two_mul]
  exact add_le_add (hb _) (hb _)

def double := probe x (companion x)

theorem double_size : normalizedHS (double x).F ≤ 3*normalizedHS x.F := by
  exact (pair_hs x.F (companion x)).trans (by linarith [companion_size x])

theorem left_identity (A : Mat x.α) :
    A*companion x-x.F*A = ∑ m, ⁅A*x.G.at' 0 0 m,x.F⁆*(x.G.at' 0 0 m)ᴴ := by
  have h : ∑ m, x.G.at' 0 0 m*(x.G.at' 0 0 m)ᴴ = 1 := by simpa using x.G.entries_right 0 0
  have hh : x.F*A = ∑ m, x.F*A*(x.G.at' 0 0 m*(x.G.at' 0 0 m)ᴴ) := by rw [← Finset.mul_sum,h,mul_one]
  rw [companion,Finset.mul_sum,hh,← Finset.sum_sub_distrib]
  refine sum_congr rfl fun m _ => ?_
  rw [Ring.lie_def]
  noncomm_ring

theorem right_identity (A : Mat x.α) :
    A*x.F-companion x*A = ∑ m, x.G.at' 0 0 m*⁅(x.G.at' 0 0 m)ᴴ*A,x.F⁆ := by
  have h : ∑ m, x.G.at' 0 0 m*(x.G.at' 0 0 m)ᴴ = 1 := by simpa using x.G.entries_right 0 0
  have hh : A*x.F = ∑ m, (x.G.at' 0 0 m*(x.G.at' 0 0 m)ᴴ)*(A*x.F) := by rw [← Finset.sum_mul,h,one_mul]
  rw [companion,Finset.sum_mul,hh,← Finset.sum_sub_distrib]
  refine sum_congr rfl fun m _ => ?_
  rw [Ring.lie_def]
  noncomm_ring

theorem drift_entry (i j : Fin 2) :
    normalizedHS ⁅(double x).G.at' 0 i j,(double x).F⁆ ≤
      ∑ m, (normalizedHS ⁅x.G.at' 0 i j*x.G.at' 0 0 m,x.F⁆+
        normalizedHS ⁅(x.G.at' 0 0 m)ᴴ*x.G.at' 0 i j,x.F⁆) := by
  change normalizedHS ⁅(x.G.doubled x.pos.le).at' 0 i j,pair x.F (companion x)⁆ ≤ _
  rw [Rotor.doubled_at]
  refine (flip_lie _ _ _).trans ?_
  rw [left_identity,right_identity,Finset.sum_add_distrib]
  refine add_le_add ((Probe.sum_hs _ _).trans (sum_le_sum fun m _ => ?_))
    ((Probe.sum_hs _ _).trans (sum_le_sum fun m _ => ?_))
  · refine (hs_mul_right _ _).trans (mul_le_of_le_one_right (normalizedHS_nonneg _) ?_)
    rw [l2_opNorm_conjTranspose]
    exact x.entry_one _ _
  · exact (hs_mul_left _ _).trans (mul_le_of_le_one_left (normalizedHS_nonneg _) (x.entry_one _ _))

end Copies
end Kpz.Yangian.Corrected
