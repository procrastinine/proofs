import Kpz.Ballistic.Lowering

/-!
# A bound for the charge deficit

Starting at a top field value, every lowering step changes the
second charge by at most a constant times the field lost. Along
a path the field losses add, so the bound depends only on its
endpoints.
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
variable {C : ℝ} {P X Y : One m} {a b : ℝ}

variable {J : Type} [Fintype J]
    (R : Resolution (two (D.act p) (D.act q)) J)

lemma advance {H : One m} {z : ℝ}
    (hx : adM H X = (a:ℂ) • X) (hy : H * Y = (z:ℂ) • Y) :
    H * (X * Y) = (↑(z+a):ℂ) • (X * Y) := by
  rw [ad_apply,sub_eq_iff_eq_add'] at hx
  rw [← Matrix.mul_assoc,hx,Matrix.add_mul,Matrix.mul_assoc,hy,Matrix.mul_smul,
    Matrix.smul_mul,Complex.ofReal_add,add_smul]

lemma identify {α β : Type} [Fintype α] [DecidableEq α] {H K : Mat α}
    (R : Resolution (two H K) J) {X : Matrix α β ℂ} (i : J) (k : Bool) (h : two H K k * X = (a:ℂ) • X)
    (hx : R.P i * X ≠ 0) : R.value i k = a := by
  have he := congrArg (fun Y : Matrix α β ℂ => R.P i * Y) h
  rw [← Matrix.mul_assoc,((R.block i).inv k).eq,R.eigen,Matrix.smul_mul,Matrix.mul_smul] at he
  exact_mod_cast smul_left_injective ℂ hx he

lemma highest (i : J) (hi : ∀ j, R.value j false ≤ R.value i false) :
    Highest D p q C (R.P i) := by
  intro X a b h ha
  have he : D.act p * R.P i = (R.value i false:ℂ) • R.P i := R.eigen i false
  rw [← Matrix.one_mul (X * _),← R.total,Finset.sum_mul]
  refine sum_eq_zero fun j _ => ?_
  by_contra hn
  have hz := identify R j false (advance h.2.1 he) hn
  linarith [hi j]

lemma Below.bound (i : J) (h : Below D p q C (R.P i) X) :
    ∃ r s : ℝ, D.act p * X = (r:ℂ) • X ∧ D.act q * X = (s:ℂ) • X ∧
      |s - R.value i true| ≤ C * (R.value i false - r) := by
  induction h with
  | start Y =>
    refine ⟨R.value i false,R.value i true,?_,?_,by simp⟩
    · rw [← Matrix.mul_assoc,show D.act p * R.P i = _ from R.eigen i false,Matrix.smul_mul]
    · rw [← Matrix.mul_assoc,show D.act q * R.P i = _ from R.eigen i true,Matrix.smul_mul]
  | @step Y Z u v hy hu _ ih =>
    obtain ⟨r,s,hr,hs,hb⟩ := ih
    refine ⟨r+u,s+v,advance hy.2.1 hr,advance hy.2.2.1 hs,?_⟩
    rw [add_sub_right_comm]
    refine (abs_add_le _ _).trans ((add_le_add hb hy.2.2.2).trans_eq ?_)
    rw [abs_of_nonpos hu]; ring

theorem deficit (hs : Splits 𝔤 p q C) (i : J)
    (hi : ∀ j, R.value j false ≤ R.value i false) (j : J) :
    |R.value j true - R.value i true| ≤ C * (R.value i false - R.value j false) := by
  by_contra hn
  have ht : ∀ X ∈ orbit D p q C (R.P i), R.P j * X = 0 := by
    intro Y hy
    induction hy using Submodule.span_induction with
    | mem Y h =>
      by_contra hne
      obtain ⟨r,s,hr,ht,hb⟩ := Below.bound R i h
      rw [identify R j false hr hne,identify R j true ht hne] at hn
      exact hn hb
    | zero => rw [Matrix.mul_zero]
    | add _ _ _ _ h₁ h₂ => rw [Matrix.mul_add,h₁,h₂,add_zero]
    | smul c _ _ hx => rw [Matrix.mul_smul,hx,smul_zero]
  have hz := ht _ (reaches hs (highest R i hi) (R.block i).nonzero)
  rw [Matrix.mul_one] at hz
  exact (R.block j).nonzero hz

end Gaps

end Kpz.Ballistic
