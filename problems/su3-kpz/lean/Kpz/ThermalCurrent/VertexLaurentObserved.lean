import Kpz.ThermalCurrent.VertexLaurentPrior

/-!
# The finite matrix iteration after tracing out one fresh register

An observation is a matrix on the earlier registers and the physical
window. Each step conjugates by the fresh sweep and the crossing, then
traces out the new register. Neither probability weights nor a choice
of basis for an invariant subspace enter the definition.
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

open Kpz.ThermalRegister
open Quadratic

variable {τ ε : Scale I} {B : ∀ i, Series (α i) d} {M : Exchange α β}
    {t : I} {ι : Type} [Fintype ι] [DecidableEq ι]


section
variable {A D : Type} [Fintype A] [DecidableEq A] [Fintype D] [DecidableEq D]

def observe (W : PairM A D) (U : PairM D ι) : Module.End ℂ (PairM A ι) where
  toFun X := Mixed.action ι trRL (Mixed.firstTwo A D ι W *
    ((Mixed.right A D ι U)ᴴ * Mixed.left A D ι X * Mixed.right A D ι U) *
    (Mixed.firstTwo A D ι W)ᴴ)
  map_add' X Y := by simp only [map_add,mul_add,add_mul]
  map_smul' z X := by simp only [map_smul,smul_mul_assoc,mul_smul_comm,RingHom.id_apply]

lemma observe_apply (W : PairM A D) (U : PairM D ι) (X : PairM A ι) :
    observe W U X = Mixed.action ι trRL (Mixed.firstTwo A D ι W *
      ((Mixed.right A D ι U)ᴴ * Mixed.left A D ι X * Mixed.right A D ι U) *
      (Mixed.firstTwo A D ι W)ᴴ) := rfl

end

lemma pack_output (t : I) (U : Table (Pair α β) ι) :
    pack t (traceOut.mapMatrix U) = Mixed.action ι trRL (pack t U) := by
  apply Mixed.ext_entry
  intro i j
  rw [Mixed.entry_action]
  change trR (siteHom _ _ 1 * (U i j t)) = trR (U i j t)
  rw [map_one,one_mul]

lemma pack_advance (t : I) (R : Table β ι) (X : Table α ι) :
    pack t (advance M (star R) X) =
      observe (M.U t) (pack t R) (pack t X) := by
  rw [advance_apply,transfer,hit,pack_output,pack_crossed,map_mul (pack t),map_mul (pack t),
    fresh_star,star_star,pack_star,pack_old,pack_fresh,observe_apply]

lemma pack_slab (t : I) (P : Source V β h) (τ : Scale I) (m : ℕ) :
    pack t (P.slab τ m) = ((P.actual τ t).Ug (r:=m))ᴴ := rfl

lemma pack_iterate (t : I) (P : Source V β h) (τ : Scale I) (m : ℕ)
    (X : Mat (Cfg d m)) (n : ℕ) :
    pack t ((advance M (P.slab τ m)^n) (fixed α X)) =
      (observe (M.U t) ((P.actual τ t).Ug (r:=m)) ^ n) (siteHom (α t) _ X) := by
  induction n with
  | zero => exact pack_fixed t X
  | succ n ih =>
    rw [pow_succ',pow_succ',mul_apply_eq_comp,mul_apply_eq_comp]
    have he := pack_advance (M:=M) t (star (P.slab τ m))
      ((advance M (P.slab τ m)^n) (fixed α X))
    rwa [star_star,pack_star,pack_slab,conjTranspose_conjTranspose,ih] at he

end Kpz.ThermalCurrent.Laurent
