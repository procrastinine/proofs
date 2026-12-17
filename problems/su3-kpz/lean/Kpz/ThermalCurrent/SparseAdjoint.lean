import Kpz.ThermalCurrent.SparseLift

/-!
# Equivariance on a set of sites

Spin covariance concerns total spin on the whole interval. For
operators supported on a subset, this action is unchanged if all
generators outside the subset are omitted. It therefore intertwines
the one-site commutator with the commutator on that subset.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.ThermalState
open Kpz.LaxFamily Kpz.ThermalTransport.Auxiliary Kpz.Yangian
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.ThermalCurrent

variable {α : Type} [Fintype α] [DecidableEq α]
    {N d n : ℕ} {G : LieAlg N} {V : Rep G (Fin d)}

open Kpz.ThermalTransport Kpz.Rows.Finite
namespace Sparse

open Turn
open scoped MatrixOrder ComplexOrder

variable {X : Fin N → Obs d n} {E : Finset (Fin n)} {M ε : ℝ}
  {H : Fin N → Matrix α α ℂ} {c : ℂ} {R : Gate α d}


/-- The generator of a simultaneous rotation of the selected sites. -/
def selected (V : Rep G (Fin d)) (E : Finset (Fin n)) (a : Fin N) :=
  ∑ i ∈ E, loc i (V.T a)

theorem Adjoint.selected_ad (ha : Adjoint V X) (he : ∀ a, OnSites E (X a))
    (a b : Fin N) :
    adM (selected V E a) (X b) = Complex.I • ∑ c, (G.f a b c : ℂ) • X c := by
  rw [← ha a b,ad_skew,ad_skew (Block.sumSpin (V.T a) n),selected,Block.sumSpin,map_sum,map_sum]
  congr 1
  exact sum_subset (subset_univ _) fun i _ hi =>
    ad_eq_zero (comm_loc_iff i (he b i hi) _)

theorem contract_spin_ad (V : Rep G (Fin d)) (Y : Local α d) (a j : Fin N) :
    contract (V.T a) (adM (siteHom α _ (V.T j)) Y) =
      Complex.I • ∑ b, (G.f j b a : ℂ) • contract (V.T b) Y := by
  have h (D P : One d) :
      contract P (adM (siteHom α _ D) Y) = contract (adM P D) Y := by
    rw [ad_apply,contract_eq,Matrix.mul_sub,← Matrix.mul_assoc,← map_mul,
      ← Matrix.mul_assoc,siteHom_apply D,trR_sub,← trR_one_kron_comm,
      ← siteHom_apply,← Matrix.mul_assoc,← map_mul,← trR_sub,← Matrix.sub_mul,← map_sub]
    rfl
  rw [h,ad_apply,V.comm]
  simp only [map_smul,map_sum,LinearMap.smul_apply,LinearMap.sum_apply,G.f_cyc a j]

theorem amplify_ad (ha : Adjoint V X) (he : ∀ a, OnSites E (X a))
    (Y : Local α d) (j : Fin N) :
    amplify V X (adM (siteHom α _ (V.T j)) Y) =
      adM (siteHom α _ (selected V E j)) (amplify V X Y) := by
  have h (b : Fin N) : adM (siteHom α _ (selected V E j))
      (auxHom α _ (contract (V.T b) Y) * siteHom α _ (X b)) =
        auxHom α _ (contract (V.T b) Y) *
          siteHom α _ (Complex.I • ∑ a, (G.f j b a : ℂ) • X a) := by
    rw [ad_mul,ad_eq_zero (aux_site_comm _ _).symm,Matrix.zero_mul,zero_add,
      ← ha.selected_ad he]
    simp only [ad_apply,map_sub,map_mul]
  rw [amplify_apply,amplify_apply,map_smul,map_sum]
  simp only [contract_spin_ad,h,map_smul,map_sum,smul_mul_assoc,mul_smul_comm,
    Finset.mul_sum,Finset.sum_mul,← Finset.smul_sum]
  rw [Finset.sum_comm]

theorem norm_selected [NeZero d] (V : Rep G (Fin d)) (E : Finset (Fin n)) (a : Fin N) :
    ‖selected V E a‖ ≤ (E.card:ℝ) * ‖V.T a‖ :=
  (norm_sum_le_of_le E (n := fun _ => ‖V.T a‖)
    (fun i _ => Kpz.Experiment.norm_loc_op_le _ _)).trans_eq (by simp)

end Sparse
end Kpz.ThermalCurrent
