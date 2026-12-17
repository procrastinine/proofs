import Kpz.ThermalRegister.PowerMetric

/-!
# An orthonormal coordinate system on a projection

Diagonalize an orthogonal projection and retain precisely the columns
with nonzero eigenvalue. This gives a rectangular isometry between a
standard finite-dimensional space and the range of the projection.
-/

noncomputable section
set_option linter.unusedSectionVars false

open Matrix Finset Kpz.LaxFamily Kpz.Yangian Kpz.ThermalCurrent Kpz.CurrentBound
open scoped Kronecker Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace Kpz.ThermalRegister.Casimir

variable {N d n : ℕ} {G : LieAlg N} {V : Rep G (Fin n)} {S : Setting N d}

open Kpz.ThermalCurrent.Reduction

variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {T : Fin N → Matrix ι ι ℂ} {P : Matrix ι ι ℂ}

lemma diagonal_isometry {r : ι → ℂ} (hr : ∀ i, r i = 0 ∨ r i = 1) :
    ∃ (m : ℕ) (E : Matrix ι (Fin m) ℂ), Eᴴ*E=1 ∧ E*Eᴴ=Matrix.diagonal r := by
  classical
  let S := {i : ι // r i = 1}
  let e := (Fintype.equivFin S).symm
  let σ := fun a => (e a).val
  have hin : Function.Injective σ := fun _ _ h => e.injective (Subtype.ext h)
  have hs (a) : r (σ a) = 1 := (e a).property
  let E : Matrix ι (Fin (Fintype.card S)) ℂ :=
    Matrix.of fun i a => if i = σ a then 1 else 0
  refine ⟨_,E,?_,?_⟩
  · ext a b
    simp [E,Matrix.mul_apply,Matrix.one_apply,hin.eq_iff,eq_comm]
  ext i j
  rw [Matrix.mul_apply,Matrix.diagonal_apply]
  rcases hr i with hi|hi
  · have hn (a) : i ≠ σ a := fun h => zero_ne_one <| hi.symm.trans ((congrArg r h).trans
      (hs a))
    simp [E,hn,hi]
  obtain ⟨a,ha⟩ := e.surjective ⟨i,hi⟩
  have ha' : σ a = i := congrArg Subtype.val ha
  rw [Finset.sum_eq_single a]
  · simp [E,ha',hi,eq_comm]
  · intro b _ h
    have hne : i ≠ σ b := fun he => h (hin (he.symm.trans ha'.symm))
    simp [E,hne]
  simp

lemma projection_diagonal (hh : Pᴴ = P) (hi : P*P=P) :
    ∃ (U : Matrix ι ι ℂ) (r : ι → ℂ), Uᴴ*U=1 ∧ U*Uᴴ=1 ∧
      P=U*Matrix.diagonal r*Uᴴ ∧ ∀ i, r i = 0 ∨ r i = 1 := by
  have h : P.IsHermitian := hh
  let U : Matrix ι ι ℂ := h.eigenvectorUnitary
  let r := fun i => (h.eigenvalues i : ℂ)
  have hu : Uᴴ*U=1 := mem_unitaryGroup_iff'.mp h.eigenvectorUnitary.2
  have hv : U*Uᴴ=1 := mem_unitaryGroup_iff.mp h.eigenvectorUnitary.2
  have hp : P = U * Matrix.diagonal r * Uᴴ := by
    have he := h.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at he
    exact he
  have hd : Matrix.diagonal r = Uᴴ * P * U := by
    rw [hp,← Matrix.mul_assoc,← Matrix.mul_assoc,hu,Matrix.one_mul,
      Matrix.mul_assoc,hu,Matrix.mul_one]
  have hd' : Matrix.diagonal r * Matrix.diagonal r = Matrix.diagonal r := by
    rw [hd,Matrix.mul_assoc,← Matrix.mul_assoc U (Uᴴ * P),← Matrix.mul_assoc,
      ← Matrix.mul_assoc U Uᴴ P,hv,Matrix.one_mul,Matrix.mul_assoc Uᴴ P,hi]
  have hr (i : ι) : r i = 0 ∨ r i = 1 := by
    have he := congrArg (fun M => M i i) hd'
    simp only [Matrix.diagonal_mul_diagonal,Matrix.diagonal_apply_eq] at he
    exact mul_eq_zero.mp (show r i * (r i - 1) = 0 by rw [mul_sub,he,mul_one,sub_self]) |>.imp
      id sub_eq_zero.mp
  exact ⟨U,r,hu,hv,hp,hr⟩

lemma projection_isometry (hh : Pᴴ = P) (hi : P*P=P) (hn : P ≠ 0) :
    ∃ (m : ℕ) (_ : NeZero m) (E : Matrix ι (Fin m) ℂ), Eᴴ*E=1 ∧ E*Eᴴ=P := by
  obtain ⟨U,r,hu,_,hp,hr⟩ := projection_diagonal hh hi
  obtain ⟨m,E,he,hp'⟩ := diagonal_isometry hr
  have hE : U*E*(U*E)ᴴ=P := by
    rw [conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc U E,hp',← hp]
  have hm : NeZero m := by
    constructor
    intro hz
    subst m
    apply hn
    rw [← hE]
    ext i j
    simp [Matrix.mul_apply]
  exact ⟨m,hm,U*E,by rw [conjTranspose_mul,Matrix.mul_assoc,
    ← Matrix.mul_assoc Uᴴ,hu,Matrix.one_mul,he],hE⟩

end Kpz.ThermalRegister.Casimir
