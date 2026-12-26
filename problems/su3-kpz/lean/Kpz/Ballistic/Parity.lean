import Kpz.Ballistic.Sector
import Kpz.Setting.GaugeDynamics
import Kpz.ThermalCurrent.VertexCommute

/-!
# Parity under conditioning on a block

For a bond invariant under a product of on-site involutions, each
term of the signed expansion already preserves parity. Taking an
expectation against one of these states therefore sends even joint
observables to even register matrices.
-/

noncomputable section

open Matrix Finset Filter Kpz.Lax Kpz.LaxFamily Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.ThermalState
open Kpz.ThermalState.Block Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.ThermalCurrent
open scoped Matrix.Norms.L2Operator Topology InnerProductSpace ComplexConjugate Kronecker

namespace Kpz.Ballistic

variable {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] {d m n : ℕ} [NeZero d]
open Kpz.Rows.Finite Kpz.Yangian
variable {g : One d} {τ : Matrix α α ℂ} {η : Bond d}

namespace Parity

omit [NeZero d] in
lemma power (h : g * g = 1) :
    (tp g : Obs d n) * tp g = 1 := by rw [tp_mul,h,tp_one]

lemma bond (hg : gᴴ = g) (hs : g * g = 1) (he : Commute η.h (tp g))
    (b : ℤ) (n : ℕ) (i : ℤ) : Commute (η.bondF b n i) (tp g) := by
  have hu : g * gᴴ = 1 := by rw [hg,hs]
  unfold Bond.bondF
  split_ifs
  · have hx := conj_tp_padL hu (L:=n) (o:=(i-b).toNat) (by omega) b η.h
    rw [hg,← he.eq,Matrix.mul_assoc η.h,power hs,Matrix.mul_one] at hx
    have hy := congrArg (· * tp g) hx
    rw [Matrix.mul_assoc,power hs,Matrix.mul_one] at hy
    exact hy.symm
  · exact Commute.zero_left _

lemma block (hg : gᴴ = g) (hs : g * g = 1) (he : Commute η.h (tp g))
    (β : ℝ) (j : ℕ) : Commute (state η β j) (tp g) := by
  unfold state Block.single density signedSum
  refine (Commute.sum_left _ _ _ fun S _ => (commute_weight _ β ?_).smul_left _).smul_left _
  exact Commute.sum_left _ _ _ fun i _ => bond hg hs he _ _ _

omit [Nonempty α] [NeZero d] in
lemma reduce {W : Obs d n} (hs : g * g = 1) (hp : Commute W (tp g))
    {A : Joint α d n} (ha : Commute A (τ ⊗ₖ tp g)) : Commute (contract W A) τ := by
  let V := siteHom α (Cfg d n) (tp g)
  have hv : V * V = 1 := by unfold V; rw [← map_mul,power hs,map_one]
  have he : τ ⊗ₖ (tp g : Obs d n) = auxHom α _ τ * V := by
    rw [auxHom_apply]; unfold V
    rw [siteHom_apply,← mul_kronecker_mul,Matrix.mul_one,Matrix.one_mul]
  rw [he] at ha
  change contract W A * τ = τ * contract W A
  rw [← contract_right,← contract_left]
  have hh : V * auxHom α _ τ = auxHom α _ τ * V := (aux_site_comm _ _).symm
  have ht (X : Joint α d n) : contract W (V * X) = contract W (X * V) :=
    Turn.contract_cycle hp X
  calc
    _ = contract W (V * (A * (auxHom α _ τ * V))) := by
      rw [ht,Matrix.mul_assoc A,Matrix.mul_assoc _ V,hv,Matrix.mul_one]
    _ = _ := by
      rw [ha.eq,← Matrix.mul_assoc,← Matrix.mul_assoc V,hh,Matrix.mul_assoc _ V V,
        hv,Matrix.mul_one]


end Parity

end Kpz.Ballistic
