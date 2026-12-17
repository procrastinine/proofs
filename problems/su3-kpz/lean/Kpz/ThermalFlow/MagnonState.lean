import Kpz.ThermalFlow.MagnonPlane
import Kpz.Rows.Reality

/-!
# Vacuum and one-flip eigenstates

The product of the highest lines has rank one. A Hamiltonian
preserving the product projection therefore acts there by a scalar.
This turns the commutator eigenvalue of a plane wave into an energy
difference between actual eigenstates.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open scoped Kronecker Fin.CommRing

namespace Kpz.Yangian.Magnon

open Periodic

variable {N d L n : ℕ} {G : LieAlg N} {V : Rep G (Fin d)}
    {p F : One d} {κ : ℝ} {h : Two d}


open Kpz.Fibre Kpz.ThermalHierarchy

private lemma one_sandwich (x : Matrix (Fin d) Unit ℂ) (M : One d) :
    ∃ z : ℂ, vacuum x * M * vacuum x = z • vacuum x := by
  let z := (xᴴ * M * x) () ()
  have he : xᴴ * M * x = z • (1 : Matrix Unit Unit ℂ) := by
    ext i j
    simp [z]
  refine ⟨(RootBasis.expectation x 1)⁻¹ * z,?_⟩
  rw [vacuum,Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,Matrix.mul_assoc x xᴴ M,
    ← Matrix.mul_assoc _ x xᴴ,Matrix.mul_assoc x (xᴴ*M) x,he,Matrix.mul_smul,
    Matrix.mul_one,Matrix.smul_mul,smul_smul,smul_smul,smul_smul]
  congr 1
  ring

lemma SimpleMode.sandwich (S : SimpleMode V p F κ) (M : One d) :
    ∃ z : ℂ, p*M*p = z • p := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,x,_,_,_,_,_,_,rfl,_⟩ := S.simple
  exact one_sandwich x M

variable [NeZero d]

theorem one_line (S : SimpleMode V p F κ) (A : ChainOp d L) :
    ∃ z : ℂ, polarized p L * A * polarized p L = z • polarized p L := by
  have he (u : Fin L → One d) : ∃ z : ℂ,
      polarized p L * tpv u * polarized p L = z • polarized p L := by
    choose f hf using fun i => S.sandwich (u i)
    refine ⟨∏ i, f i,?_⟩
    simp only [polarized,tp,tpv_mul,hf,tpv_smul]
  have he' (u : Fin L → Kpz.Setting.Lt d) : ∃ z : ℂ,
      polarized p L * Kpz.Setting.Fv u * polarized p L = z • polarized p L :=
    he _
  choose f hf using he'
  refine ⟨∑ u, Kpz.Setting.cf u A * f u,?_⟩
  conv_lhs => rw [← Kpz.Setting.complete A]
  simp only [Finset.mul_sum,Finset.sum_mul,Finset.sum_smul,Matrix.mul_smul,
    Matrix.smul_mul,hf,smul_smul]

variable [NeZero L]

theorem simple_eigenstates (S : SimpleMode V p F κ) {w : ℝ} (H : Hopping h p F w)
    {A : ChainOp d L} (hc : Commute A (polarized p L)) {k : ℝ} {ε : ℂ}
    (he : adM A (plane p F k L) = ε • plane p F k L) :
    polarized p L ≠ 0 ∧ plane p F k L ≠ 0 ∧
      ∃ z : ℂ, A * polarized p L = z • polarized p L ∧
        A * plane p F k L = (z + ε) • plane p F k L := by
  obtain ⟨z,hz⟩ := one_line S A
  have hp : polarized p L * polarized p L = polarized p L := by
    rw [polarized,tp_mul,H.idem]
  rw [← hc.eq,Matrix.mul_assoc,hp] at hz
  refine ⟨?_,plane_ne_zero H k,z,hz,?_⟩
  · intro h
    exact H.flipped_ne (0 : Fin L) (by rw [flipped,h,Matrix.mul_zero])
  have hw : plane p F k L * A = z • plane p F k L := by
    simp only [plane,flipped,Finset.sum_mul,Finset.smul_sum,Matrix.smul_mul,Matrix.mul_assoc,
      ← hc.eq,hz,Matrix.mul_smul]
    exact sum_congr rfl fun _ _ => smul_comm _ _ _
  rw [ad_apply,hw,sub_eq_iff_eq_add] at he
  rw [he,add_smul,add_comm]

end Kpz.Yangian.Magnon
