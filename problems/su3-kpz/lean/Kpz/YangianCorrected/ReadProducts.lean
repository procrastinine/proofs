import Kpz.YangianCorrected.SignDrift
import Kpz.YangianCorrected.ReadingAlgebra

/-!
# Reading ordinary products and products with an adjoint

For a unitary rotor an adjoint entry can be represented by an entry
of the inverse. In the quotient this is an entry of the adjugate, so
the same measurements give commutator bounds for both kinds of product.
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
namespace Probe

variable {I : Type*} {K : ℝ} {h : ℕ}
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 600000

theorem inverse_field (R : I → Probe K h) (hK : 0 ≤ K) :
    ∃ V : Block (tame R), (∀ t i j, member R t (V i j) = ((R t).G.at' 0 j i)ᴴ) ∧
      V.map (reduce R false) = sharp (rotation R false hK 0) := by
  let U (t : I) := flatten ((R t).G.at' 0)
  have hU : Represents (field R hK 0) U := fun _ => rfl
  obtain ⟨V,hV,hL,-⟩ := hU.inverse (fun t => (R t).G.unit_right)
    (fun t => by simp only [U,Rotor.at_zero]; exact (R t).G.unit)
  refine ⟨V,fun t i j => hV.entry t i j,?_⟩
  refine left_inv_eq_right_inv ?_ (rotation_constant R false hK).2.2
  rw [rotation,← Matrix.map_mul,hL]
  exact Matrix.map_one _ (map_zero _) (map_one _)

private theorem sharp_mem {A : Type*} [Ring A] [Algebra ℂ A] {B : Subalgebra ℂ A} {g : Block A}
    (h : ∀ i j k l, g i j*g k l ∈ B) (i j k l : Fin 2) : sharp g j i*g k l ∈ B := by
  rw [sharp_apply]
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta,Fin.mk_one,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.of_apply,Matrix.cons_val',Matrix.cons_val_fin_one,neg_mul] <;> first | exact h _ _ _ _ | exact B.neg_mem (h _ _ _ _)

namespace Reading

variable (P : I → Probe K h) (size : I → ℝ) (hs : ∀ t, 0 ≤ size t)

def doubled : Reading P (Copies.double ∘ P) where
  extend t := auxHom (P t).α (Fin 2)
  restrict t := Copies.restriction (P t).F (Copies.companion (P t))
  size := size
  nonneg := hs

theorem doubled_pair (t : I) (i j k l : Fin 2) :
    (Copies.double (P t)).G.at' 0 i j*(Copies.double (P t)).G.at' 0 k l =
      auxHom (P t).α (Fin 2) ((P t).G.at' 0 i j*(P t).G.at' 0 k l) := by
  change ((P t).G.doubled (P t).pos.le).at' 0 i j*((P t).G.doubled (P t).pos.le).at' 0 k l = _
  rw [(P t).G.doubled_at (P t).pos.le 0 i j,(P t).G.doubled_at (P t).pos.le 0 k l,← mul_kronecker_mul,Rotor.flip_sq,auxHom_apply]

theorem doubled_adjoint (t : I) (i j k l : Fin 2) :
    ((Copies.double (P t)).G.at' 0 i j)ᴴ*(Copies.double (P t)).G.at' 0 k l =
      auxHom (P t).α (Fin 2) (((P t).G.at' 0 i j)ᴴ*(P t).G.at' 0 k l) := by
  change (((P t).G.doubled (P t).pos.le).at' 0 i j)ᴴ*((P t).G.doubled (P t).pos.le).at' 0 k l = _
  rw [(P t).G.doubled_at (P t).pos.le 0 i j,(P t).G.doubled_at (P t).pos.le 0 k l,conjTranspose_kronecker,Rotor.flip_star,
    ← mul_kronecker_mul,Rotor.flip_sq,auxHom_apply]

theorem doubled_products (hK : 0 ≤ K)
    (hh : ∀ i j k l, rotation (Copies.double ∘ P) false hK 0 i j*rotation (Copies.double ∘ P) false hK 0 k l ∈
      (doubled P size hs).algebra) (i j m : Fin 2) : ∃ c : ℝ, 0 ≤ c ∧ ∀ t,
      normalizedHS ⁅(P t).G.at' 0 i j*(P t).G.at' 0 0 m,(P t).F⁆+
      normalizedHS ⁅((P t).G.at' 0 0 m)ᴴ*(P t).G.at' 0 i j,(P t).F⁆ ≤ c*(doubled P size hs).cost t := by
  let R := Copies.double ∘ P
  let r := doubled P size hs
  let G := field R hK 0
  obtain ⟨V,hV,hd⟩ := inverse_field R hK
  obtain ⟨a,ha,he⟩ := r.read (A:=G i j*G 0 m)
    (X:=fun t => (P t).G.at' 0 i j*(P t).G.at' 0 0 m)
    (fun t => by rw [map_mul]; exact doubled_pair P t i j 0 m)
    (by rw [map_mul]; exact hh i j 0 m)
  obtain ⟨b,hb,hf⟩ := r.read (A:=V m 0*G i j)
    (X:=fun t => ((P t).G.at' 0 0 m)ᴴ*(P t).G.at' 0 i j)
    (fun t => by rw [map_mul,hV]; exact doubled_adjoint P t 0 m i j)
    (by
      rw [map_mul,show reduce R false (V m 0) = sharp (rotation R false hK 0) m 0 from congrFun (congrFun hd m) 0]
      exact sharp_mem (g:=rotation R false hK 0) hh 0 m i j)
  exact ⟨a+b,add_nonneg ha hb,fun t => (add_le_add (he t) (hf t)).trans_eq (by rw [add_mul])⟩

end Reading
end Probe
end Kpz.Yangian.Corrected
