import Kpz.ThermalDefect.PathExchange

/-!
# A scalar reversal on the physical site

Rotation of the rectangular tableau preserves its joint Jucys–Murphy
eigenspace. The reversal commutes with total spin and hence acts
as a scalar on the irreducible copy.
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalState.Fusion Kpz.Profile Kpz.Profile.Scatter
open scoped Kronecker ComplexConjugate Topology

namespace Kpz.ThermalDefect.Slots

variable {d k a s b m n : ℕ}
  {ι κ μ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype μ] [DecidableEq μ] {P : Placement k d b m}

open Equiv
variable {N : ℕ} {G : LieAlg N} {F : Rep G (Fin k)} {V : Rep G (Fin d)}

def reverseSites (k n : ℕ) : Mat (Cfg k n) :=
  Matrix.of fun x y => if x ∘ Fin.rev = y then 1 else 0

lemma reverse_sites_lift (ι : Type) [Fintype ι] [DecidableEq ι] (k n : ℕ) :
    siteHom ι (Cfg k n) (reverseSites k n) = slotPerm ι k n Fin.revPerm := by
  ext ⟨a,x⟩ ⟨b,y⟩
  have h := slotPerm_left (Fin.revPerm) (1 : PairM ι (Cfg k n)) a b x y
  rw [mul_one] at h
  rw [h,siteHom_apply,kronecker_apply,reverseSites,Matrix.of_apply]
  by_cases he : a = b <;> simp [Matrix.one_apply,he,Fin.revPerm]

lemma reverse_local (p : Fin n) (M : One k) :
    reverseSites k n * loc p M = loc p.rev M * reverseSites k n := by
  apply siteHom_injective (α:=Unit)
  rw [map_mul,map_mul,reverse_sites_lift,← thA_site,← thA_site,slot_equivariant]
  rfl

lemma reverse_total (M : One k) :
    Commute (reverseSites k n) (∑ p, loc p M) := by
  change _ * _ = _ * _
  rw [Finset.mul_sum,Finset.sum_mul]
  exact Finset.sum_equiv Fin.revPerm (by simp) (fun p _ => reverse_local p M)

theorem Placement.IsPath.reversed (h : P.IsPath) :
    (P.j*P.p) * (reverseSites k (b*m) * P.j) = reverseSites k (b*m) * P.j := by
  let L := (1 : Mat Unit) ⊗ₖ P.j
  let S := slotPerm Unit k (b*m) Fin.revPerm
  let E := (1 : Mat Unit) ⊗ₖ (P.j*P.p)
  have hs : E * (S * L) = S * L := by
    apply Matrix.ext_of_mulVec_single
    intro y
    rw [← mulVec_mulVec,← mulVec_mulVec]
    apply (h.project _).mpr
    apply PathSpace.reverse _ slotPerm_herm
    apply (h.project _).mp
    rw [mulVec_mulVec]
    simp only [L,← mul_kronecker_mul,Matrix.mul_assoc,P.left,Matrix.mul_one]
  have heq : S = (1 : Mat Unit) ⊗ₖ (reverseSites k (b*m)) :=
    (reverse_sites_lift Unit k (b*m)).symm
  simp only [heq,E,L,← mul_kronecker_mul,Matrix.one_mul] at hs
  ext x y
  simpa [kronecker_apply] using congrFun (congrFun hs ((),x)) ((),y)

theorem Placement.IsPath.scalar_reverse (h : P.IsPath) (hv : P.Carries F V) :
    ∃ c : ℂ, reverseSites k (b*m) * P.j = c • P.j := by
  let U := reverseSites k (b*m)
  let W := P.p * (U * P.j)
  have hw : P.j * W = U * P.j := by
    rw [show P.j * W = (P.j*P.p) * (U*P.j) by unfold W; rw [Matrix.mul_assoc]]
    exact h.reversed
  have ha (x) : W * V.T x = V.T x * W := by
    have hc := (reverse_total (n:=b*m) (F.T x)).eq
    change U * _ = _ * U at hc
    have ht : P.j * (W * V.T x) = P.j * (V.T x * W) := by
      rw [← Matrix.mul_assoc,hw,Matrix.mul_assoc,← hv x,
        ← Matrix.mul_assoc,hc,Matrix.mul_assoc,hw.symm,
        ← Matrix.mul_assoc,hv x,Matrix.mul_assoc]
    simpa only [← Matrix.mul_assoc,P.left,Matrix.one_mul] using congrArg (P.p * ·) ht
  obtain ⟨c,he⟩ := V.irred W ha
  exact ⟨c,by rw [he,Matrix.mul_smul,Matrix.mul_one] at hw; exact hw.symm⟩

end Kpz.ThermalDefect.Slots
