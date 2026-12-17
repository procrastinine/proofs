import Kpz.ThermalCurrent.VertexLaurentHS

/-!
# Spin covariance of the finite crossed transfer

The physical charge and the two register charges form one conserved
operator before the partial trace. After the trace the charge of the
fresh register disappears from the commutator.
-/

noncomputable section
set_option linter.unusedSectionVars false

open Matrix Finset Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Profile
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.ThermalCurrent.Laurent

universe u

variable {I : Type u} {α β : I → Type}
    [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] [∀ i, Nonempty (α i)]
    [∀ i, Fintype (β i)] [∀ i, DecidableEq (β i)] [∀ i, Nonempty (β i)]
    {d N k l n m p : ℕ} {G : LieAlg N} {V : Rep G (Fin d)} {h : ℝ}

open Kpz.Lax Kpz.ThermalTransport.Auxiliary

variable {B : ∀ i, Series (α i) d} {M : Exchange α β}
    {X Y Z : Family (Pair α β)} {ε : Scale I}

variable {τ : Scale I} {J : Noise τ β N} {P Q : Data α N}

variable {ι : Type} [Fintype ι] [DecidableEq ι]
    {A L : Table α ι} {R S : Table β ι}
    {U W H : Table (Pair α β) ι}

variable {D E : Fin N → Mat ι} {c : I → ℂ}

variable {T : Fin N → Family α} {V₀ : Fin N → Mat (Fin d)} {R₀ : Table β (Fin d)} {c₀ : I → ℂ}

variable {χ u v : ℝ} {t : I} {w : List (Index d)}

def advance (M : Exchange α β) (R : Table β ι) : Module.End ℂ (Table α ι) where
  toFun := transfer M R
  map_add' A D := by simp only [transfer,hit,map_add,mul_add,add_mul]
  map_smul' z A := by
    change transfer M R (z • A) = z • transfer M R A
    simp only [transfer,hit,map_smul,smul_mul_assoc,mul_smul_comm]

lemma advance_apply (M : Exchange α β) (R : Table β ι) (A : Table α ι) :
    advance M R A = transfer M R A := rfl

lemma advance_scale (M : Exchange α β) (R : Table β ι) (z : I → ℂ) (A : Table α ι) :
    advance M R (z • A) = z • advance M R A := by
  have hc (U : Table (Pair α β) ι) : crossed M (z • U) = z • crossed M U := by
    ext i j : 1
    change M.act (z • U i j) = z • M.act (U i j)
    rw [Exchange.act_apply,Exchange.act_apply,mul_smul_comm,smul_mul_assoc]
  rw [advance_apply,advance_apply,transfer,transfer,hit,hit,earlier_scale,mul_smul_comm,
    smul_mul_assoc,hc]
  ext i j : 1
  ext1 t
  exact map_smul (contract (α:=α t) (1:Mat (β t))) (z t) _

lemma advance_pow_scale (M : Exchange α β) (R : Table β ι) (z : I → ℂ) (A : Table α ι)
    (n : ℕ) : (advance M R ^ n) (z • A) = z • (advance M R ^ n) A := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ',mul_apply_eq_comp,mul_apply_eq_comp,ih,advance_scale]

lemma advance_pow_hs (M : Exchange α β) (hu : star R * R = 1) (t : I)
    (A : Table α ι) (n : ℕ) : hs t ((advance M R ^ n) A) ≤ hs t A := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ',mul_apply_eq_comp]; exact (hs_transfer _ _ hu).trans ih

lemma traceOut_ad (X : Family (Pair α β)) (Y : Family β) :
    traceOut (right α Y * X - X * right α Y) = 0 := by
  ext1 t
  change contract (α:=α t) (1:Mat (β t)) (siteHom (α t) (β t) (Y t)*X t-X t*siteHom (α t) (β t) (Y t)) = 0
  rw [contract_eq,map_one,Matrix.one_mul,trR_sub,siteHom_apply,trR_one_kron_comm,sub_self]

lemma traceOut_joint (U : Table (Pair α β) ι) (A : Table α ι) (Y : Family β) :
    let H := earlierTable β A + Matrix.scalar ι (right α Y)
    traceOut.mapMatrix (H*U-U*H) =
      A * traceOut.mapMatrix U - traceOut.mapMatrix U * A := by
  dsimp only
  rw [add_mul,mul_add,add_sub_add_comm,map_add]
  have he : traceOut.mapMatrix (Matrix.scalar ι (right α Y)*U - U*Matrix.scalar ι (right α Y)) = 0 := by
    ext i j : 1
    change traceOut ((_ - _:Table (Pair α β) ι) i j) = 0
    rw [Matrix.sub_apply,Matrix.scalar_apply,Matrix.diagonal_mul,Matrix.mul_diagonal]
    exact traceOut_ad _ _
  rw [he,add_zero,map_sub]
  ext i j : 1
  change traceOut ((earlierTable β A*U) i j) - traceOut ((U*earlierTable β A) i j) = _
  simp only [Matrix.mul_apply,earlier_apply,map_sum,traceOut_left,traceOut_right,Matrix.sub_apply]
  rfl

structure Covariance (M : Exchange α β) (T : Fin N → Family α) (D : Fin N → Mat ι)
    (R : Table β ι) : Prop where
  herm : ∀ a, star (jointSpin T D a) = jointSpin T D a
  charge : ∀ a, ∃ Y : Family β,
    let H := earlierTable β (jointSpin T D a) + Matrix.scalar ι (right α Y)
    crossed M H = H ∧ Commute H (freshTable α R) ∧ Commute H (star (freshTable α R))

namespace Covariance

variable (hc : Covariance M T D R)
include hc

lemma pulse_map (a : Fin N) (A : Table α ι) :
    advance M R (pulse T D a A) = pulse T D a (advance M R A) := by
  obtain ⟨Y,hY,hR,hS⟩ := hc.charge a
  let H := earlierTable β (jointSpin T D a) + Matrix.scalar ι (right α Y)
  let F := freshTable α R
  have ht : earlierTable β (pulse T D a A) = H*earlierTable β A - earlierTable β A*H := by
    unfold H pulse
    rw [map_sub,map_mul,map_mul,add_mul,mul_add,scalar_earlier,add_sub_add_right_eq_sub]
  have hk : hit M R (pulse T D a A) = H*hit M R A - hit M R A * H := by
    rw [hit,hit,ht]
    change crossed M (F*(H*earlierTable β A-earlierTable β A*H)*star F) =
      H * crossed M (F*earlierTable β A*star F) - crossed M (F*earlierTable β A*star F)*H
    have h₁ : F*H = H*F := hR.eq.symm
    have h₂ : H*star F = star F*H := hS.eq
    rw [mul_sub,sub_mul,← mul_assoc F H,h₁,mul_assoc H,mul_assoc H,
      ← mul_assoc F (earlierTable β A),mul_assoc _ H,h₂,← mul_assoc _ (star F) H,map_sub,
      map_mul (crossed M) H,map_mul (crossed M) _ H]
    rw [show crossed M H = H from hY]
  rw [advance_apply,transfer,hk]
  exact traceOut_joint ..

lemma total_map (A : Table α ι) :
    advance M R (totalLap T D A) = totalLap T D (advance M R A) := by
  simp only [totalLap,map_sum,hc.pulse_map]

lemma pow_map (A : Table α ι) (n : ℕ) :
    (advance M R ^ n) (totalLap T D A) = totalLap T D ((advance M R ^ n) A) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ',mul_apply_eq_comp,mul_apply_eq_comp,ih,hc.total_map]

end Covariance
end Kpz.ThermalCurrent.Laurent
