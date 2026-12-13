module

public import Squeezing.WeakAxisChain
public import Squeezing.GraphSpinQuenchWords
public import Squeezing.DiffuseBasis

@[expose] public section

/-!
# Two reversed spins on the polarized chain

We use the product basis polarized along x. A rotation about z at two
sites creates exactly two reversals, and interchanging either endpoint
with a third site moves a single reversal.
-/

noncomputable section
namespace Squeezing.WeakAxis
open Finset ChainOperators SpinTraces OAT HybridCasimir GuardHilbert Exchange
  CollectiveTraces Conjecture GraphEnergy Mixed QuarticThermal
open scoped ComplexConjugate InnerProductSpace
open Complex (I)
variable {N : ℕ} [NeZero N] {b : ℕ} {g a h : ℝ} {v w : Space N}

namespace Trace
open GraphSpin.Quench (single double double_iff single_z)
open HybridProduct


def amplitude (v : Space N) (i j : Fin N) := ⟪ket (double i j),v⟫_ℂ

def changeAt (v : Space N) (j : Fin N) := v - permute (Equiv.swap j (j+1)) v

theorem change_norm (v : Space N) :
    ∑ j, ‖changeAt v j‖^2 = 4 * expval (kinetic N) v := by
  rw [kinetic_eval,Clipped.Path.cycleEnergy,mul_sum]
  apply sum_congr rfl
  intro j _
  rw [changeAt,Radius.separation_norm]
  ring

omit [NeZero N] in
theorem double_z (i j : Fin N) :
    site Z i (site Z j (plusX N)) = (1/4:ℂ) • ket (double i j) := by
  rw [single_z,map_smul,site,smul_apply,DiffuseSpin.z_flips,double]
  module

omit [NeZero N] in
theorem transported (p : Equiv.Perm (Fin N)) (i j : Fin N) :
    permute p (ket (double i j)) = ket (double (p i) (p j)) := by
  have hh := Radius.Cells.site_relabel p Z i (site Z j (plusX N))
  rw [Radius.Cells.site_relabel p Z j,show permute p (plusX N) = plusX N from rfl,
    double_z,double_z,map_smul] at hh
  exact (smul_right_injective (Space N) (by norm_num : (1/4:ℂ) ≠ 0)) hh

theorem amplitude_diff (v : Space N) (i j : Fin N) (hi : i ≠ j) (hj : i ≠ j+1) :
    amplitude (changeAt v j) i j = amplitude v i j - amplitude v i (j+1) := by
  let p := Equiv.swap j (j+1)
  have hp : permute p (permute p v) = v := by
    rw [←permute_mul]
    unfold p
    rw [Equiv.swap_mul_self]
    rfl
  have he := (permute p).inner_map_map (ket (double i j)) (permute p v)
  rw [hp,transported] at he
  unfold p at he
  rw [Equiv.swap_apply_of_ne_of_ne hi hj,Equiv.swap_apply_left] at he
  unfold amplitude changeAt
  rw [inner_sub_right,he]

theorem source (v : Space N) (g : ℝ) :
    ⟪generator N g (plusX N),v⟫_ℂ = (g:ℂ) * ((1/4:ℂ) * ∑ i, amplitude v i (i+1)) := by
  rw [generator_plus,inner_smul_left,Complex.conj_ofReal,axial,sum_apply,sum_inner]
  simp only [mul_apply_eq_comp,double_z,inner_smul_left,map_div₀,map_one,map_ofNat,
    amplitude,mul_sum]

end Trace
end Squeezing.WeakAxis
