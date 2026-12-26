import Kpz.Ballistic.Peak
import Kpz.ThermalCurrent.VertexQuadraticLink

/-!
# Changes of a field value between successive levels

The operators linking two levels transform as the adjoint representation.
Sandwiching that relation between weight projections bounds the change
of a field value by a constant depending only on the field and the Lie
algebra, uniformly over all levels.
-/

noncomputable section

open Matrix Finset Filter Kpz.Lax Kpz.LaxFamily Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.ThermalState
open Kpz.ThermalState.Block Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.ThermalCurrent
open scoped Matrix.Norms.L2Operator Topology InnerProductSpace ComplexConjugate Kronecker

namespace Kpz.Ballistic

open Kpz.Yangian Kpz.ThermalOrder Kpz.ThermalCurrent.Reduction

variable {N d m : ℕ} {𝔤 : LieAlg N} {V : Rep 𝔤 (Fin d)}
    {D : Rep 𝔤 (Fin m)} {p q : Fin N → ℝ}

namespace Gaps
open Kpz.ThermalCurrent.ShortRoot

variable {B : Rep 𝔤 (Fin d)} {U : One d} {W : One m} {r t : ℝ}
    (E : Transition D B)

def changeBound (𝔤 : LieAlg N) (p : Fin N → ℝ) := ∑ b, ∑ a, ∑ c, |p a| * |𝔤.f a b c|

lemma changeBound_nonneg (𝔤 : LieAlg N) (p : Fin N → ℝ) : 0 ≤ changeBound 𝔤 p := by
  unfold changeBound
  positivity

lemma sandwich (b : Fin N) (hu : U * B.act p = (r:ℂ) • U)
    (hw : D.act p * W = (t:ℂ) • W) :
    ((r-t:ℝ):ℂ) • (U * E.E b * W) =
      ∑ a, ∑ c, ((p a:ℂ)*Complex.I*(𝔤.f a b c:ℂ)) • (U * E.E c * W) := by
  have h : B.act p * E.E b - E.E b * D.act p =
      ∑ a, ∑ c, ((p a:ℂ)*Complex.I*(𝔤.f a b c:ℂ)) • E.E c := by
    simp only [Rep.act,Matrix.sum_mul,Matrix.mul_sum,Matrix.smul_mul,Matrix.mul_smul,
      ← sum_sub_distrib,← smul_sub,E.vector,Finset.smul_sum,smul_smul,mul_assoc]
  have he := congrArg (fun Y : Matrix (Fin d) (Fin m) ℂ => U * Y * W) h
  rw [Matrix.mul_sub,Matrix.sub_mul,← Matrix.mul_assoc U,hu,Matrix.smul_mul,
    Matrix.smul_mul,← Matrix.mul_assoc U (E.E b),Matrix.mul_assoc (U * _),hw,
    Matrix.mul_smul,← sub_smul,← Complex.ofReal_sub] at he
  simpa only [Matrix.mul_sum,Matrix.sum_mul,Matrix.smul_mul,Matrix.mul_smul] using he

lemma change_le (b : Fin N) (hu : U * B.act p = (r:ℂ) • U)
    (hw : D.act p * W = (t:ℂ) • W) (hn : U * E.E b * W ≠ 0)
    (hb : ∀ c, ‖U * E.E c * W‖ ≤ ‖U * E.E b * W‖) :
    |r-t| ≤ changeBound 𝔤 p := by
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr hn)
  rw [← Real.norm_eq_abs,← Complex.norm_real,← norm_smul,sandwich E b hu hw]
  have hh : ∑ a, ∑ c, |p a| * |𝔤.f a b c| ≤ changeBound 𝔤 p :=
    single_le_sum (f:=fun j => ∑ a, ∑ c, |p a| * |𝔤.f a j c|) (fun _ _ => by positivity)
      (mem_univ b)
  refine le_trans (norm_sum_le _ _) (le_trans ?_ (mul_le_mul_of_nonneg_right hh (norm_nonneg _)))
  rw [Finset.sum_mul]
  refine sum_le_sum fun a _ => (norm_sum_le _ _).trans ?_
  rw [Finset.sum_mul]
  refine sum_le_sum fun c _ => ?_
  rw [norm_smul,norm_mul,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,
    Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (hb c) (by positivity)

variable {J L : Type} [Fintype J] [Fintype L]
    (R : Resolution (two (D.act p) (D.act q)) J)
    (S : Resolution (two (B.act p) (B.act q)) L)

include E in
lemma connect (i : L) :
    ∃ j, |S.value i false - R.value j false| ≤ changeBound 𝔤 p ∧
      |S.value i true - R.value j true| ≤ changeBound 𝔤 q := by
  have he : ∃ b, S.P i * E.E b ≠ 0 := by
    by_contra! h
    apply (S.block i).nonzero
    rw [← Matrix.mul_one (S.P i),← E.norm,Finset.mul_sum]
    exact sum_eq_zero fun b _ => by rw [← Matrix.mul_assoc,h,Matrix.zero_mul]
  obtain ⟨a,ha⟩ := he
  obtain ⟨j,hj⟩ := hit R (show (S.P i * E.E a)ᴴ ≠ 0 by
    intro hz
    apply ha
    simpa only [conjTranspose_conjTranspose,conjTranspose_zero] using congrArg Matrix.conjTranspose hz)
  have hx : S.P i * E.E a * R.P j ≠ 0 := by
    intro hz
    apply hj
    simpa only [conjTranspose_mul,(R.block j).herm,conjTranspose_zero] using
      congrArg Matrix.conjTranspose hz
  obtain ⟨b,_,hb⟩ := exists_max_image univ (fun x => ‖S.P i * E.E x * R.P j‖)
    ⟨a,mem_univ a⟩
  have hn := norm_pos_iff.mp ((norm_pos_iff.mpr hx).trans_le (hb _ (mem_univ a)))
  have hs (k : Bool) :
      S.P i * two (B.act p) (B.act q) k = (S.value i k:ℂ) • S.P i :=
    ((S.block i).inv k).eq.trans (S.eigen i k)
  exact ⟨j,change_le (p:=p) E b (hs false) (R.eigen j false) hn (fun c => hb c (mem_univ c)),
    change_le (p:=q) E b (hs true) (R.eigen j true) hn (fun c => hb c (mem_univ c))⟩

end Gaps

end Kpz.Ballistic
