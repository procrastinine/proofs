import Kpz.ThermalCorrected.Affine
import Kpz.ThermalCorrected.IsotropicWave
import Kpz.ThermalCorrected.EdgeResponse

/-!
# Adding a field at the left site of each bond

With this convention the current through a bond does not change.
On an open chain only the last site needs an additional field.
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalState Kpz.ThermalTransport.FiniteRow
namespace Kpz.ThermalState

variable {d : ℕ} [NeZero d] {p q : One d} {η θ : Bond d}

def fieldBond (hp : pᴴ = p) : Bond d :=
  Bond.ofHerm (loc 0 p) (by rw [conjTranspose_loc,hp])

theorem fieldBond_HZ (hp : pᴴ = p) (n : ℕ) :
    (fieldBond hp).HZ 0 (n+1) = ∑ i : Fin n, loc i.castSucc p := by
  rw [HZ_bonds]
  refine sum_congr rfl fun i _ => ?_
  rw [Bond.bondF,dite_eq_left (by omega)]
  change padL d 0 (n+1) ((i.val:ℤ)-0).toNat 2 (loc 0 p) = _
  rw [sub_zero,Int.toNat_natCast,padL_loc (r:=2) (L:=n+1) (o:=i.val) (by omega) 0 0 i.castSucc rfl]

theorem fieldBond_conserves (hp : pᴴ = p) (h : Commute p q) : (fieldBond hp).Conserves q := by
  have ht := site_total h (0:Fin 2)
  rw [Fin.sum_univ_two] at ht
  exact ht.eq

theorem affineBond_conserves (h : η.Conserves q) (h' : θ.Conserves q) (x : ℝ) :
    (affineBond η θ x).Conserves q := by
  rw [Bond.Conserves,affineBond_h,Matrix.add_mul,Matrix.mul_add _ η.h,Matrix.smul_mul,
    Matrix.mul_smul,h,h']

theorem fieldBond_current (hp : pᴴ = p) (η : Bond d) (x : ℝ) (q : One d) :
    (affineBond η (fieldBond hp) x).jcur2 q = η.jcur2 q := by
  have ht : Commute (fieldBond hp).h (loc 1 q) := loc_comm (by decide : (0:Fin 2) ≠ 1) p q
  rw [Bond.jcur2,affineBond_h,Matrix.add_mul,Matrix.mul_add _ η.h,Matrix.smul_mul,
    Matrix.mul_smul,ht.eq,add_sub_add_right_eq_sub]
  rfl

theorem affineBond_isotropic {S : Kpz.Yangian.Corrected.Cartesian (One d)}
    (h : Isotropic η S) (h' : ∀ i, θ.Conserves (S i)) (x : ℝ) :
    Isotropic (affineBond η θ x) S :=
  ⟨h.herm,h.vector,fun i => affineBond_conserves (h.conserves i) (h' i) x⟩

end Kpz.ThermalState
