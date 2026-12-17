import Kpz.ThermalCurrent.VertexRootAction

/-!
# Highest vectors on a finite summand

Restrict a generic positive Cartan element to matrices supported
on a summand. Among its eigenvalues choose one with largest real
part. A positive root would strictly increase that real part, so
each raising operator annihilates the selected eigenvector.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Yangian
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.ThermalCurrent


namespace Reduction

open scoped ComplexOrder


open PairSpectrum

variable {N d : ℕ} {G : LieAlg N} {V : Rep G (Fin d)}
    {α : Type} [Fintype α] [DecidableEq α] {B : Rep G α}
    {I J F : Type} [Fintype I] [Fintype J] [Fintype F] {R : RootBasis V I J}
    {H : I → Mat α} {E : J → Mat α} {P : PairSpectrum V B F}

variable (P : PairSpectrum V B F) (k : F) (R : RootBasis V I J) (hV : V.cT ≠ 0)

def support : Submodule ℂ (PairM (Fin d) α) where
  carrier := {X | P.P k * X = X}
  zero_mem' := mul_zero _
  add_mem' := by
    intro X Y hx hy
    rw [Set.mem_ofPred_eq] at *
    rw [mul_add,hx,hy]
  smul_mem' := by
    intro c X hx
    change P.P k * X = X at hx
    change P.P k * (c • X) = c • X
    rw [mul_smul_comm,hx]

def highest : Submodule ℂ (PairM (Fin d) α) where
  carrier := {X | P.P k * X = X ∧ ∀ j, lift B hV (R.E j) * X = 0}
  zero_mem' := by simp
  add_mem' := by
    rintro X Y ⟨hx,hx'⟩ ⟨hy,hy'⟩
    exact ⟨by rw [mul_add,hx,hy],fun j => by rw [mul_add,hx',hy',add_zero]⟩
  smul_mem' := by
    rintro z X ⟨hx,hx'⟩
    exact ⟨by rw [mul_smul_comm,hx],fun j => by rw [mul_smul_comm,hx',smul_zero]⟩

lemma highest_H (a : I) (X : PairM (Fin d) α) (hx : X ∈ highest P k R hV) :
    lift B hV (R.H a) * X ∈ highest P k R hV := by
  obtain ⟨hp,he⟩ := hx
  constructor
  · rw [← mul_assoc,(lift_inv hV P k (R.cartan a)).eq,mul_assoc,hp]
  intro j
  have ha := lift_bracket B hV (R.cartan a) (R.root j)
  rw [R.eig,map_smul,ad_skew,neg_eq_iff_eq_neg,ad_apply,sub_eq_iff_eq_add] at ha
  rw [← mul_assoc,ha,add_mul,Matrix.neg_mul,smul_mul_assoc,mul_assoc,he,mul_zero,
    smul_zero,neg_zero,add_zero]

lemma maximal (A : PairM (Fin d) α) (ha : Commute (P.P k) A) :
    ∃ (z : ℂ) (X : PairM (Fin d) α), P.P k * X = X ∧ X ≠ 0 ∧ A * X = z • X ∧
      ∀ (w : ℂ) (Y : PairM (Fin d) α), P.P k * Y = Y → Y ≠ 0 → A * Y = w • Y →
        w.re ≤ z.re := by
  let S : Set ℂ := {z | ∃ X, P.P k * X = X ∧ X ≠ 0 ∧ A * X = z • X}
  have hf : S.Finite := by
    apply (Module.End.finite_hasEigenvalue (LinearMap.mulLeft ℂ A)).subset
    rintro z ⟨X,_,hn,he⟩
    exact Module.End.hasEigenvalue_of_hasEigenvector (x:=X)
      ⟨Module.End.mem_eigenspace_iff.mpr he,hn⟩
  have hn : support P k ≠ ⊥ := by
    intro he
    have hh : P.P k ∈ support P k := P.idem k
    rw [he,Submodule.mem_bot] at hh
    exact P.nonzero k hh
  have hs : S.Nonempty := by
    apply eigenvector hn
    intro X hx
    change P.P k * X = X at hx
    change P.P k * (A*X) = A*X
    rw [← mul_assoc,ha.eq,mul_assoc,hx]
  obtain ⟨z,⟨X,hx,hx',he⟩,hm⟩ := Set.exists_max_image S Complex.re hf hs
  exact ⟨z,X,hx,hx',he,fun w Y hy hy' hw => hm w ⟨Y,hy,hy',hw⟩⟩

theorem highest_nonempty {u : I → ℝ} (hu : ∀ j, 0 < R.values u j) :
    highest P k R hV ≠ ⊥ := by
  have hl : R.linearH u ∈ lieImage V :=
    (lieImage V).sum_mem (fun a _ => (lieImage V).smul_mem (u a:ℂ) (R.cartan a))
  obtain ⟨z,X,hx,hn,he,hm⟩ := maximal P k _ (lift_inv hV P k hl)
  have hp : X ∈ highest P k R hV := by
    refine ⟨hx,fun j => ?_⟩
    by_contra hh
    have ha := lift_bracket B hV hl (R.root j)
    rw [R.linearH_eig,map_smul,ad_apply,sub_eq_iff_eq_add] at ha
    have hf := hm ((R.values u j:ℂ) + z) _ (by
      rw [← mul_assoc,(lift_inv hV P k (R.root j)).eq,mul_assoc,hx]) hh (by
        rw [← mul_assoc,ha,add_mul,smul_mul_assoc,mul_assoc,he,mul_smul_comm,add_smul])
    rw [Complex.add_re,Complex.ofReal_re] at hf
    linarith [hu j]
  intro hb
  rw [hb,Submodule.mem_bot] at hp
  exact hn hp

end Reduction
end Kpz.ThermalCurrent
