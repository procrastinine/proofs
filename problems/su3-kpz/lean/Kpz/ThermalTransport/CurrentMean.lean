import Kpz.ThermalTransport.Rotations
import Kpz.ThermalTransport.StackEstimate
import Kpz.ThermalCurrent.VertexBlocks
import Kpz.ThermalState.MarginalSpin

/-!
# Invariant means of swept currents

A finite sweep preserves spin invariance on densities in its dual
action. In particular the current has mean zero after any number of
sweeps in every invariant product of blocks. This places no symmetry
restriction on the other operand in a correlation.
-/

noncomputable section
open Matrix Kpz.Setting Kpz.Rows Kpz.Rows.Finite Kpz.Lax Kpz.CurrentBound Kpz.LaxFamily
open Kpz.ThermalState Kpz.ThermalState.Block Kpz.ThermalCurrent Kpz.Yangian
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace Kpz.ThermalTransport
open Auxiliary

variable {d n m : ℕ} [NeZero d] {η : Bond d} {β : ℝ}
    {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] {R : Gate α d}
    {q : One d}
    {P : Obs d n}

omit [NeZero d] [Nonempty α] in
theorem ptrA_commute {Q : Matrix α α ℂ} {q : Obs d n} {X : Joint α d n}
    (h : Commute X (auxHom α _ Q + siteHom α _ q)) : Commute (ptrA X) q := by
  have he := congrArg ptrA h.eq
  rw [Matrix.mul_add,Matrix.add_mul,Rows.ptrA_add,Rows.ptrA_add,ptrA_aux_mul,
    ptrA_mul_siteHom,ptrA_siteHom_mul] at he
  exact add_left_cancel he

omit [NeZero d] [Nonempty α] in
theorem unitary_commute {ι : Type} [Fintype ι] [DecidableEq ι] {U B : Matrix ι ι ℂ}
    (hu : Uᴴ*U = 1) (hu' : U*Uᴴ = 1) (h : Commute U B) : Commute Uᴴ B := by
  rw [commute_iff_eq]
  calc
    _ = Uᴴ * (B * (U*Uᴴ)) := by rw [hu',Matrix.mul_one]
    _ = _ := by rw [← Matrix.mul_assoc B,← h.eq,← Matrix.mul_assoc,← Matrix.mul_assoc,
      hu,Matrix.one_mul]

omit [Nonempty α] in
theorem density_commute (hp : RotationInvariant η R P) :
    RotationInvariant η R (R.TcA P) := by
  intro p B he hr
  have hc := sweep_commutes hr n
  have hs := unitary_commute R.Ug_unitary.1 R.Ug_unitary.2 hc
  have hh : Commute (siteHom α _ P) (auxHom α _ B) := (aux_site_comm _ _).symm
  have hm := hh.add_right ((hp p B he hr).map (siteHom α _))
  exact ptrA_commute ((hc.mul_left hm).mul_left hs)

omit [NeZero d] in
theorem density_adjoint (R : Gate α d) (P Y : Obs d n) :
    ntr (P * R.TcU Y) = ntr (R.TcA P * Y) := by
  have ht := R.trace_TcU_adj Y Pᴴ
  rw [Matrix.conjTranspose_conjTranspose,Gate.TcA,ptrA_conjTranspose,Matrix.conjTranspose_mul,
    Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,conjTranspose_siteHom,
    Matrix.conjTranspose_conjTranspose,← Matrix.mul_assoc] at ht
  rw [ntr,ht]
  rfl

theorem zero_iterate (hp : RotationInvariant η R P)
    {Y : Obs d n} (hY : ∀ D : Obs d n, RotationInvariant η R D → ntr (D * Y) = 0) (m : ℕ) :
    ntr (P * (R.pow m).TcU Y) = 0 := by
  rw [Gate.TcU_pow]
  induction m generalizing P with
  | zero => exact hY _ hp
  | succ m ih =>
    rw [Function.iterate_succ_apply',density_adjoint]
    exact ih (density_commute hp)

namespace GibbsLimit

variable (g : GibbsLimit η β)

omit [Nonempty α] in
theorem testBond_zero (hs : CurrentSymmetry η q R) {x : ℕ} (hx : x+2 ≤ n) (hp : RotationInvariant η R P) :
    ntr (P * padL d 0 n x 2 (g.testBond q)) = 0 := by
  rw [testBond,map_smul,Matrix.mul_smul,ntr_smul,hp.current_zero hs hx,mul_zero]

theorem swept_zero (hs : CurrentSymmetry η q R) 
    {x : ℕ} (hx : x+2 ≤ n) (hp : RotationInvariant η R P) (m : ℕ) :
    ntr (P * (R.pow m).TcU (padL d 0 n x 2 (g.testBond q))) = 0 :=
  zero_iterate hp (fun _ h' => g.testBond_zero hs hx h') m

end GibbsLimit
end Kpz.ThermalTransport
