import Kpz.Ballistic.Jet

/-!
# Exact overlap at one cut

The current pairs with the derivative of a pass through the two
ends. Subtract the full charge at the incoming end and transfer the
physical prefix to the outgoing end. This leaves two distant
correlations and the register recorded at the cut.
-/

noncomputable section

open Matrix Finset Filter Kpz.Lax Kpz.LaxFamily Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.ThermalState
open Kpz.ThermalState.Block Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.ThermalCurrent
open scoped Matrix.Norms.L2Operator Topology InnerProductSpace ComplexConjugate Kronecker

namespace Kpz.Ballistic

variable {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] {d m n : ℕ} [NeZero d]
open Kpz.ThermalDefect Kpz.Yangian
variable {η : Bond d} {β : ℝ} {ψ q : One d} {X E : Term α d} {b : Bool}
variable {R : Gate α d} {Q P : Matrix α α ℂ}
open Kpz.ThermalOrder

section
variable {ι : Type} [Fintype ι] [DecidableEq ι] (K Y : Matrix ι ι ℂ)

def pairing : Matrix ι ι ℂ →ₗ[ℂ] ℂ where
  toFun A := connected K 1 A Y
  map_add' := by
    intro A B
    simp only [connected,gibbs_add,add_mul]
    ring
  map_smul' := by
    intro z A
    simp only [connected,Matrix.smul_mul,gibbs_smul,smul_eq_mul,RingHom.id_apply]
    ring

lemma paired (A : Matrix ι ι ℂ) : pairing K Y A = connected K 1 A Y := rfl

lemma pairing_sub (Z A : Matrix ι ι ℂ) :
    pairing K (Y-Z) A = pairing K Y A - pairing K Z A := by
  simp only [paired,connected,gibbs_sub,mul_sub]
  ring
end

namespace Jet
variable (J : Jet η R)

def response (β : ℝ) (P : Matrix α α ℂ) (ψ : One d) (Q : Matrix α α ℂ) (q : One d) (n : ℕ) :=
  pairing (J.state β P ψ false n) (J.last false n) (fullCharge Q q (n+1))

def currentPair (β : ℝ) (P : Matrix α α ℂ) (ψ : One d) (n : ℕ) : Obs d (n+1) →ₗ[ℂ] ℂ :=
  (pairing (J.state β P ψ false n) (J.extensive n)).comp (siteHom α _).toLinearMap

lemma overlap (hp : J.Symmetry P ψ) (hq : J.Symmetry Q q) (β : ℝ) (j : Fin n) :
    J.currentPair β P ψ n (placeAt (η.jcur2 q) n j.val) + J.response β P ψ Q q n =
      pairing (J.state β P ψ false n) (J.farEnd n) (record R Q (n+1) j.succ.val) +
      (pairing (J.state β P ψ true n) (J.last true n) (siteHom α _ (left j.succ q)) +
        pairing (J.state β P ψ false n) (J.last false n)
          (siteHom α _ (Kpz.Yangian.right j.succ q))) := by
  have hj : siteHom α _ (placeAt (η.jcur2 q) n j.val) =
      -spinDeriv (J.energy false n) (chargeOn Q q (Iio j.succ)) := by
    rw [energy,J.localize]
    exact cut_current hq.physical.conserved (hq.boundary false) j
  have hs : pairing (J.state β P ψ false n) (J.farEnd n)
      (chargeOn Q q (Iio j.succ)) =
      pairing (J.state β P ψ true n) (J.last true n) (siteHom α _ (left j.succ q)) +
      pairing (J.state β P ψ false n) (J.farEnd n) (record R Q (n+1) j.succ.val) := by
    rw [prefix_slide hq.gate,map_add]
    exact congrArg (· + _) (connected_slide R.Ug_unitary.1 R.Ug_unitary.2 (J.slide hp β n) _ _)
  change pairing _ _ (siteHom α _ _) + _ = _
  rw [hj,map_neg,paired,connected_deriv (J.stationary hp β false n),neg_neg,J.rate,
    ← paired,pairing_sub,hs,response,charge_split Q q j.succ,map_add]
  abel

end Jet

end Kpz.Ballistic
