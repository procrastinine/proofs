import Kpz.ThermalRegister.LeviBlocks
import Kpz.Yangian.LeviBound

/-!
# Propagation from the highest vector to the full summand

Orthogonal projection of each original spin to grade zero gives
a Hermitian generating family for the Levi action. A commuting
operator acting by a scalar on a single nonzero vector must act
by the same scalar on the entire irreducible summand.
-/

noncomputable section
set_option linter.unusedSectionVars false

open Matrix Finset Kpz.LaxFamily Kpz.Yangian Kpz.ThermalCurrent Kpz.CurrentBound
open scoped Kronecker Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace Kpz.ThermalRegister.Casimir

variable {N d n : ℕ} {G : LieAlg N} {V : Rep G (Fin n)} {S : Setting N d}
variable {L J : Type} [Fintype L] [Fintype J] {R : RootBasis V L J}
  {ρ ω η : L → ℝ} {x : Fin N → ℝ} {s : ℝ} {X : Matrix (Fin n) Unit ℂ}
variable [NeZero d] {B : Rep S.𝔤 (Fin N)} {A : Rep S.𝔤 (Fin n)}
  {U : RootBasis A L J} {M : One N} {v : Fin N → ℂ}

open Kpz.ThermalCurrent.Reduction

variable {P : One n}

def leviGen (A : Rep S.𝔤 (Fin n)) (B : Rep S.𝔤 (Fin N))
    (x : Fin N → ℝ) (a : Fin N) : One n := A.lc (zeroMetric B x *ᵥ axis a)

lemma leviGen_herm (hb : IsAdjoint B) (A : Rep S.𝔤 (Fin n))
    (x : Fin N → ℝ) (a : Fin N) :
    (leviGen A B x a)ᴴ = leviGen A B x a := by
  have he : A.lc (axis a) = A.T a := by
    unfold axis
    rw [A.lc_single,one_smul]
  rw [leviGen,zeroMetric,midGrade,sub_mulVec,one_mulVec,map_sub,
    ← mulVec_mulVec,adjoint_act hb,← A.comm_act_lc,← A.comm_act_lc,he]
  simp only [conjTranspose_sub,conjTranspose_mul,A.act_herm,A.herm]
  noncomm_ring

lemma leviGen_total (A : Rep S.𝔤 (Fin n)) (hv : B.act x *ᵥ v = 0) :
    A.lc v = ∑ a, v a • leviGen A B x a := by
  have he : ∑ a, v a • axis a = v := by
    funext i
    simp [axis]
  simp only [leviGen,← map_smul,← mulVec_smul,← map_sum,← mulVec_sum,he,
    levi_metric_fix hv]

lemma leviGen_inv (D : Block (leviGen A B x) P)
    (hv : B.act x *ᵥ v = 0) : Commute P (A.lc v) := by
  rw [leviGen_total A hv]
  change P * _ = _ * P
  simp only [Finset.mul_sum,Finset.sum_mul,mul_smul_comm,smul_mul_assoc,
    fun a => (D.inv a).eq]

lemma leviGen_fixed (hw : B.act x * B.act x * B.act x = B.act x) (a : Fin N) :
    B.act x *ᵥ zeroMetric B x *ᵥ axis a = 0 := by
  rw [mulVec_mulVec,levi_metric_left hw,zero_mulVec]

lemma leviGen_grade (hw : B.act x * B.act x * B.act x = B.act x)
    (hb : IsAdjoint B) (A : Rep S.𝔤 (Fin n)) (a : Fin N) :
    Commute (A.act x) (leviGen A B x a) := by
  have he := leviGen_fixed hw a
  rw [adjoint_act hb] at he
  rw [leviGen]
  exact sub_eq_zero.mp ((A.comm_act_lc _ _).trans (by rw [he,map_zero]))

lemma block_eigen {I : Type} {T : I → One n} (D : Block T P)
    (ht : ∀ a, (T a)ᴴ = T a) {Z : One n} (hc : ∀ a, Commute Z (T a))
    {z : ℂ} (hx : P * X = X) (hn : X ≠ 0) (he : Z * X = z • X) :
    Z * P = z • P := by
  let M := Module.End.eigenspace (LinearMap.mulLeft ℂ P) 1 ⊓
    Module.End.eigenspace (LinearMap.mulLeft ℂ Z) z
  have hm (Y : One n) : Y ∈ M ↔ P * Y = Y ∧ Z * Y = z • Y := by
    dsimp only [M]
    rw [Submodule.mem_inf,Module.End.mem_eigenspace_iff,
      Module.End.mem_eigenspace_iff,one_smul]
    rfl
  have hs : Stable T M := by
    constructor
    · intro i Y hy
      obtain ⟨hp,hz⟩ := (hm Y).mp hy
      apply (hm _).mpr
      exact ⟨by rw [← Matrix.mul_assoc,(D.inv i).eq,Matrix.mul_assoc,hp],
        by rw [← Matrix.mul_assoc,(hc i).eq,Matrix.mul_assoc,hz,mul_smul_comm]⟩
    intro W Y hy
    obtain ⟨hp,hz⟩ := (hm Y).mp hy
    exact (hm _).mpr ⟨by rw [← Matrix.mul_assoc,hp],
      by rw [← Matrix.mul_assoc,hz,smul_mul_assoc]⟩
  have hy : X * Xᴴ ∈ M := (hm _).mpr
    ⟨by rw [← Matrix.mul_assoc,hx],by rw [← Matrix.mul_assoc,he,Matrix.smul_mul]⟩
  exact ((hm P).mp (D.range hs ht (fun Y h => ((hm Y).mp h).1) hy
    (mt Matrix.self_mul_conjTranspose_eq_zero.mp hn))).2


theorem levi_highest_column [Nonempty J] (H : RootFrame U ρ)
    (hb : IsAdjoint B) (hx : A.act x = U.linearH ω)
    (D : Block (leviGen A B x) P) :
    ∃ (η : L → ℝ) (X : Matrix (Fin n) Unit ℂ), P*X=X ∧ X ≠ 0 ∧
      (∀ a, U.H a * X = (η a:ℂ) • X) ∧ ∀ j, U.values ω j = 0 → U.E j * X = 0 := by
  obtain ⟨u,hu⟩ := H.chamber
  have ht (a : L) : Commute P (U.H a) := by
    rw [← hVec_lc H.positive.ne' U a]
    exact leviGen_inv D (by rw [adjoint_act hb,ad_hVec H.positive.ne' hx])
  have hr (j : J) (hj : U.values ω j = 0) : Commute P (U.E j) := by
    rw [← eVec_lc H.positive.ne' U j]
    apply leviGen_inv D
    rw [adjoint_act hb,ad_eVec H.positive.ne' hx,
      show ω ⬝ᵥ U.rootWeight j = 0 from hj,Complex.ofReal_zero,zero_smul]
  obtain ⟨η,Y,hy,hn,hY,hE⟩ := highest_corner U ω hu D.idem D.nonzero ht hr
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hi
  let e := Matrix.single j () (1:ℂ)
  refine ⟨η,Y*e,by rw [← Matrix.mul_assoc,hy],?_,fun a => ?_,fun k hk => ?_⟩
  · intro hz
    have he := congrArg (fun X => X i ()) hz
    apply hj
    simpa [e, Matrix.mul_apply, Matrix.single_apply] using he
  · rw [← Matrix.mul_assoc,hY,Matrix.smul_mul]
  rw [← Matrix.mul_assoc,hE k hk,Matrix.zero_mul]

lemma levi_weight_occurs (hn : X ≠ 0)
    (ht : ∀ a, U.H a * X = (η a:ℂ) • X)
    (hr : ∀ j, U.values ω j = 0 → U.E j * X = 0) :
    0 < Module.finrank ℂ (U.leviHighest U.H U.E ω η) := by
  have hm : Xᵀ ∈ U.leviHighest U.H U.E ω η := by
    constructor
    · intro i hi
      rw [← transpose_mul,hr i hi,transpose_zero]
    intro a
    rw [← transpose_mul,ht,transpose_smul]
  refine Submodule.one_le_finrank_iff.mpr (fun h => hn ?_)
  rw [h,Submodule.mem_bot] at hm
  exact Matrix.transpose_injective (hm.trans Matrix.transpose_zero.symm)

end Kpz.ThermalRegister.Casimir
