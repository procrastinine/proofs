import Kpz.ThermalRegister.Contragredient
import Kpz.Yangian.RootIdentity

/-!
# The adjoint Casimir shift

When a spin is moved through a transposed intertwiner, the additional
commutators contract against the structure constants. The Jacobi
identity reduces this term to the adjoint Casimir on that one spin.
-/

noncomputable section
set_option linter.unusedSectionVars false

open Matrix Finset Kpz.LaxFamily Kpz.Yangian
open scoped Kronecker

namespace Kpz.ThermalRegister

variable {N : ℕ} {G : LieAlg N}
  {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  (A : Rep G α) (B : Rep G β)

open Kpz.CurrentBound

theorem f_bracket (a : Fin N) :
    (∑ b, ∑ c, (G.f a b c:ℂ) • adM (A.T c) (A.T b)) =
      (-Complex.I * G.Cadj) • A.T a := by
  have h (b : Fin N) : adM (A.T b) (adM (A.T b) (A.T a)) =
      Complex.I • ∑ c, (G.f a b c:ℂ) • adM (A.T c) (A.T b) := by
    rw [show adM (A.T b) (A.T a) = _ from A.comm b a, map_smul, map_sum]
    refine congrArg (Complex.I • ·) <| sum_congr rfl fun c _ => ?_
    rw [map_smul, G.f_anti a b c, Complex.ofReal_neg, neg_smul, ad_skew (A.T c), smul_neg]
  have ht : ∑ b, adM (A.T b) (adM (A.T b) (A.T a)) = (G.Cadj:ℂ) • A.T a :=
    A.cas_T a
  simp only [h, ← Finset.smul_sum] at ht
  rw [← smul_smul, ← ht, smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul]

theorem left_f_bracket (a : Fin N) :
    (∑ b, ∑ c, (G.f a b c:ℂ) • adM (siteL (κ:=β) A c) (siteL A b)) =
      (-Complex.I * G.Cadj) • siteL A a := by
  have he := congrArg (auxHom α β) (f_bracket A a)
  simp only [map_sum, map_smul, ad_apply, map_sub, map_mul, auxHom_apply] at he
  exact he

theorem f_double (L : Fin N → Mat α) (M : Mat α) (a : Fin N) :
    (2:ℂ) • (∑ b, ∑ c, (G.f a b c:ℂ) • adM (L c) (adM (L b) M)) =
      adM (∑ b, ∑ c, (G.f a b c:ℂ) • adM (L c) (L b)) M := by
  have hswap :
      (∑ b, ∑ c, (G.f a b c:ℂ) • adM (L c) (adM (L b) M)) =
      -(∑ b, ∑ c, (G.f a b c:ℂ) • adM (L b) (adM (L c) M)) := by
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine sum_congr rfl fun b _ => ?_
    rw [← Finset.sum_neg_distrib]
    exact sum_congr rfl fun c _ => by rw [G.f_anti23 a c b, Complex.ofReal_neg, neg_smul]
  rw [two_smul]
  conv_lhs => rhs; rw [hswap]
  simp only [← sub_eq_add_neg, ← Finset.sum_sub_distrib, ← smul_sub,
    ad_sum_left, ad_smul_left]
  refine sum_congr rfl fun b _ => sum_congr rfl fun c _ => ?_
  congr 1
  simp only [ad_apply]
  noncomm_ring

theorem crossing_shift (M : PairM α β) (a : Fin N) :
    ∑ b, ∑ c, ((1/2:ℂ) * G.f a b c) • adM (siteL A c) (adM (siteL A b) M) =
      (Complex.I * G.Cadj / 4) • (M * siteL A a - siteL A a * M) := by
  have h := f_double (G := G) (siteL A) M a
  rw [left_f_bracket, ad_smul_left, ad_skew (siteL A a) M, smul_neg, neg_mul, neg_smul,
    neg_neg] at h
  simp only [mul_smul, ← Finset.smul_sum]
  rw [← ad_apply]
  linear_combination (norm := module) (1/4:ℂ) • h

end Kpz.ThermalRegister
