import Kpz.ThermalRegister.PowerHighest
import Kpz.ThermalCurrent.VertexRootTop

/-!
# Construction of all positive integral powers

Tensoring two highest vectors and taking an irreducible summand
gives a realization of the sum of their weights. Inductively every
positive multiple of one realized weight has the required common
Cartan and raising coordinates.
-/

noncomputable section
set_option linter.unusedSectionVars false

open Matrix Finset Kpz.LaxFamily Kpz.Yangian Kpz.ThermalCurrent Kpz.CurrentBound
open scoped Kronecker Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace Kpz.ThermalRegister.Casimir

variable {N d n : ℕ} {G : LieAlg N} {V : Rep G (Fin n)} {S : Setting N d}
variable {L J : Type} [Fintype L] [Fintype J] {R : RootBasis V L J}
  {ρ ω η : L → ℝ} {x : Fin N → ℝ} {s : ℝ} {X : Matrix (Fin n) Unit ℂ}
open Kpz.ThermalCurrent.Reduction

variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {T : Fin N → Matrix ι ι ℂ} {P : Matrix ι ι ℂ}

open PairSpectrum

variable {m p : ℕ} {W : Rep G (Fin m)} {B : Rep G (Fin p)}
  {U : RootBasis W L J} {U' : RootBasis B L J}

lemma tensor_brackets (W : Rep G (Fin m)) (B : Rep G (Fin p)) :
    HasBrackets G (generators W B) := by
  intro a b
  have hg : adM (generators W B a) (generators W B b) =
      joint (adM (W.T a) (W.T b)) (adM (B.T a) (B.T b)) := by
    simp only [generators,joint,ad_apply,add_mul,mul_add,← mul_kronecker_mul,
      Matrix.mul_one,Matrix.one_mul,sub_kron,kron_sub]
    abel
  rw [← ad_apply,hg,ad_apply,ad_apply,W.comm,B.comm]
  simp only [generators,joint,smul_kronecker,kronecker_smul,smul_add,sum_add_distrib,
    sum_kron,kron_sum]

lemma tensor_lc (W : Rep G (Fin m)) (B : Rep G (Fin p)) (z : Fin N → ℂ) :
    ∑ b, z b • generators W B b = joint (W.lc z) (B.lc z) := by
  simp only [generators,joint,W.lc_apply,B.lc_apply,smul_kronecker,kronecker_smul,
    smul_add,sum_add_distrib,sum_kron,kron_sum]

lemma matching_hVec (hV : V.cT ≠ 0) (h : Matching U V R.H R.E) (a : L) :
    W.lc (hVec R a) = U.H a := by
  obtain ⟨z,hz,hz'⟩ := h.cartan a
  rw [hVec,← hz',coords_lc hV,hz]

lemma matching_eVec (hV : V.cT ≠ 0) (h : Matching U V R.H R.E) (j : J) :
    W.lc (eVec R j) = U.E j := by
  obtain ⟨z,hz,hz'⟩ := h.positive j
  rw [eVec,← hz',coords_lc hV,hz]

theorem Realizes.add (hV : V.cT ≠ 0) (h : Realizes R ω) (k : Realizes R η) :
    Realizes R (ω + η) := by
  obtain ⟨m,hm,W,U,hu,X,hx⟩ := h
  obtain ⟨p,hp,B,U',hu',Y,hy⟩ := k
  obtain ⟨Z,hz,he,ht⟩ := highest_tensor hx hy
  refine power_of_action hV (generators_herm W B) (tensor_brackets W B) hz
    (fun a => ?_) (fun j => ?_)
  · rw [tensor_lc,matching_hVec hV hu,matching_hVec hV hu',ht]
  rw [tensor_lc,matching_eVec hV hu,matching_eVec hV hu',he]

theorem Realizes.powers (hV : V.cT ≠ 0) (h : Realizes R ω) (s : ℕ) (hs : 1 ≤ s) :
    Realizes R ((s:ℝ) • ω) := by
  induction s, hs using Nat.le_induction with
  | base => simpa using h
  | succ s _ ih =>
    rw [Nat.cast_succ,add_smul,one_smul]
    exact ih.add hV h

end Kpz.ThermalRegister.Casimir
