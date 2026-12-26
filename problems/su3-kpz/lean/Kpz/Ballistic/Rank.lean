import Kpz.Ballistic.Weight

/-!
# Rank and kernel of a nonnegative spin form

We identify linear functionals on Lie directions with vectors using
the invariant inner product. In these coordinates the range of the
symmetric operator is a subspace of the same Lie algebra.
-/

noncomputable section

open Matrix Finset Filter Kpz.Lax Kpz.LaxFamily Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.ThermalState
open Kpz.ThermalState.Block Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.ThermalCurrent
open scoped Matrix.Norms.L2Operator Topology InnerProductSpace ComplexConjugate Kronecker

namespace Kpz.Ballistic

variable {d m n : ℕ} [NeZero d]
open Kpz.ThermalDefect Kpz.Yangian

open Kpz.ThermalOrder MeasureTheory
namespace Drude

variable {η : Bond d} {β : ℝ} {ψ q : One d}
variable {N : ℕ} {𝔤 : LieAlg N} {V : Rep 𝔤 (Fin d)}
    {k : Two d} {σ : ℝ} {y p v : Fin N → ℝ}

variable (Q : QuadraticForm ℝ (Fin N → ℝ))

def operator : Module.End ℝ (Fin N → ℝ) where
  toFun x i := QuadraticMap.associatedHom ℝ Q x (Pi.single i 1)
  map_add' x y := by ext i; rw [map_add,LinearMap.add_apply,Pi.add_apply]
  map_smul' r x := by ext i; rw [map_smul,LinearMap.smul_apply,Pi.smul_apply,RingHom.id_apply]

def rank := Module.finrank ℝ (LinearMap.range (operator Q))

lemma pairing (x y : Fin N → ℝ) :
    y ⬝ᵥ operator Q x = QuadraticMap.associatedHom ℝ Q x y := by
  conv_rhs => rw [pi_eq_sum_univ' y]
  simp only [map_sum,map_smul,smul_eq_mul,dotProduct]
  rfl

lemma diagonal (x : Fin N → ℝ) : x ⬝ᵥ operator Q x = Q x :=
  (pairing Q _ _).trans (QuadraticMap.associated_eq_self_apply ℝ Q _)

lemma symmetry (x y : Fin N → ℝ) : x ⬝ᵥ operator Q y = y ⬝ᵥ operator Q x := by
  rw [pairing,pairing,QuadraticMap.associated_isSymm]

lemma kernel (h : ∀ x, 0 ≤ Q x) (x : Fin N → ℝ) : operator Q x = 0 ↔ Q x = 0 := by
  constructor
  · intro hx
    rw [← diagonal Q,hx,dotProduct_zero]
  · intro hx
    refine dotProduct_eq_zero _ fun y => ?_
    rw [dotProduct_comm]
    by_contra hn
    let r := -(Q y+1) / (2 * (y ⬝ᵥ operator Q x))
    have hr := h (y + r • x)
    rw [← diagonal Q,map_add,map_smul,add_dotProduct,dotProduct_add,dotProduct_add,
      dotProduct_smul,dotProduct_smul,smul_dotProduct,smul_dotProduct,diagonal,
      diagonal,hx,symmetry Q x y] at hr
    have hh := div_mul_cancel₀ (-(Q y+1)) (mul_ne_zero two_ne_zero hn)
    change r * _ = _ at hh
    simp only [smul_eq_mul,mul_zero] at hr
    nlinarith

lemma rank_pos {x : Fin N → ℝ} (hx : 0 < Q x) : 1 ≤ rank Q := by
  have hh : operator Q x ≠ 0 := by
    intro he
    rw [← diagonal Q,he,dotProduct_zero] at hx
    exact hx.false
  have hn : Nontrivial (LinearMap.range (operator Q)) :=
    ⟨⟨⟨_,x,rfl⟩,0,fun h => hh (congrArg Subtype.val h)⟩⟩
  exact Module.finrank_pos

end Drude

end Kpz.Ballistic
