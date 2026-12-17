import Kpz.ThermalCurrent.VertexLaurentExpansion
import Kpz.Experiment.TwistBound

/-!
# Expectation over the fresh register

The partial trace is a bimodule map over the old register. On each
separated word it replaces the fresh coefficient by its normalized
trace, which preserves every operator norm estimate in the rapidity
parameter.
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

variable {τ : Scale I} {g : ℕ → Prop}

def traceOut : Family (Pair α β) →ₗ[ℂ] Family α where
  toFun X i := contract (1:Mat (β i)) (X i)
  map_add' _ _ := funext fun _ => map_add _ _ _
  map_smul' z X := funext fun i => map_smul (contract (α := α i) (1:Mat (β i))) z (X i)

def expect : Family (Pair α β) →ₗ[ℂ] Family (Pair α β) :=
  (left β).toLinearMap.comp traceOut

lemma expect_eq (X : Family (Pair α β)) : expect X = left β (traceOut X) := rfl

lemma traceOut_left (X : Family α) (Y : Family (Pair α β)) :
    traceOut (left β X * Y) = X * traceOut Y :=
  funext fun i => contract_left (1:Mat (β i)) (Y i) (X i)

lemma traceOut_right (X : Family (Pair α β)) (Y : Family α) :
    traceOut (X * left β Y) = traceOut X * Y :=
  funext fun i => contract_right (1:Mat (β i)) (X i) (Y i)

lemma traceOut_old (X : Family α) : traceOut (left β X) = X := by
  ext1 i
  change contract (1:Mat (β i)) (auxHom _ _ (X i)) = X i
  rw [contract_aux,ntr_one,one_smul]

def mean (Y : Family β) : I → ℂ := fun i => ntr (Y i)

lemma Bound.mean {Y : Family β} (hy : Bound τ n Y) : Bound τ n (Laurent.mean Y) := by
  obtain ⟨C,hC,hY⟩ := hy
  refine ⟨C,hC,fun i => ?_⟩
  refine le_trans ?_ (hY i)
  rw [Laurent.mean,ntr,mul_comm,← div_eq_mul_inv]
  exact Kpz.Experiment.norm_trace_div_card_le _

lemma traceOut_fresh (Y : Family β) : traceOut (right α Y) = mean Y • (1:Family α) := by
  ext1 i
  change contract (1:Mat (β i)) ((1:Mat (α i)) ⊗ₖ Y i) = ntr (Y i) • 1
  rw [contract_eq,map_one,Matrix.one_mul,trR_kron]

lemma expect_left (X : Family α) (Y : Family (Pair α β)) :
    expect (left β X * Y) = left β X * expect Y := by
  rw [expect_eq,traceOut_left,map_mul,expect_eq]

lemma expect_right (X : Family (Pair α β)) (Y : Family α) :
    expect (X * left β Y) = expect X * left β Y := by
  rw [expect_eq,traceOut_right,map_mul,expect_eq]

lemma expect_old (X : Family α) : expect (left β X) = left β X := by
  rw [expect_eq,traceOut_old]

lemma expect_fresh (Y : Family β) :
    expect (right α Y) = right α (mean Y • (1:Family β)) := by
  rw [expect_eq,traceOut_fresh]
  ext1 i
  change auxHom _ _ (ntr (Y i) • 1) = siteHom _ _ (ntr (Y i) • 1)
  rw [map_smul,map_smul,map_one,map_one]

lemma expect_mean (Y : Family β) : expect (right α Y) = mean Y • (1:Family (Pair α β)) := by
  rw [expect_fresh]
  ext1 i
  change siteHom _ _ (ntr (Y i) • (1:Mat (β i))) = ntr (Y i) • (1:Mat (α i × β i))
  rw [map_smul,map_one]

lemma expect_dagger (X : Family (Pair α β)) : expect (dagger X) = dagger (expect X) := by
  rw [expect_eq,expect_eq,left_star]
  congr 1
  ext1 i
  change contract (1:Mat (β i)) (X i)ᴴ = (contract (1:Mat (β i)) (X i))ᴴ
  rw [← contract_star,conjTranspose_one]

lemma expect_scale (z : I → ℂ) (X : Family (Pair α β)) : expect (z • X) = z • expect X := by
  ext1 i
  change auxHom _ _ (contract (1:Mat (β i)) (z i • X i)) = z i • auxHom (α i) (β i) (contract (1:Mat (β i)) (X i))
  rw [map_smul,map_smul]

lemma Expansion.expectation (hx : Expansion B τ g n X) : Expansion B τ g n (expect X) := by
  induction hx with
  | zero => rw [map_zero]; exact .zero
  | add _ _ x y => rw [map_add]; exact .add x y
  | term w hw hg hy =>
    rw [expect_left,expect_fresh]
    exact .term w hw hg ((hy.mean.smul .one).mono (by omega))

lemma Expansion.scale {z : I → ℂ} (hz : Bound τ m z) (hx : Expansion B τ g n X) :
    Expansion B τ g (m+n) (z • X) := by
  induction hx with
  | zero => rw [smul_zero]; exact .zero
  | add _ _ x y => rw [smul_add]; exact .add x y
  | @term w hw hg Y hy =>
    rw [← mul_smul_comm,show z • right α Y = right α (z • Y) from
      funext fun i => (map_smul (siteHom (α i) (β i)) (z i) (Y i)).symm]
    exact .term w hw hg (hz.smul hy)

end Kpz.ThermalCurrent.Laurent
