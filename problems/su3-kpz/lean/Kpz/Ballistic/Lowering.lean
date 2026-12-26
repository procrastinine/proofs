import Kpz.Ballistic.JointGaps

/-!
# Generating a representation by lowering the field

Start from a nonzero projection at maximal field and apply only
operators that do not increase the field. The space generated this
way is stable under every Lie generator. To see this, commute the
generator past the first lowering operator. Its commutator gives
another Lie generator acting on a shorter product.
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

inductive Below (D : Rep 𝔤 (Fin m)) (p q : Fin N → ℝ) (C : ℝ) (P : One m) : One m → Prop
  | start (Y : One m) : Below D p q C P (P * Y)
  | step {Y Z : One m} {a b : ℝ} (hy : Shift D p q C Y a b) (ha : a ≤ 0)
      (hz : Below D p q C P Z) : Below D p q C P (Y * Z)

def orbit (D : Rep 𝔤 (Fin m)) (p q : Fin N → ℝ) (C : ℝ) (P : One m) :=
  Submodule.span ℂ {X | Below D p q C P X}

lemma Below.right (h : Below D p q C P X) (W : One m) : Below D p q C P (X * W) := by
  induction h with
  | start Y => rw [Matrix.mul_assoc]; exact .start _
  | step hy ha _ ih => rw [Matrix.mul_assoc]; exact .step hy ha ih

lemma Shift.lower (h : Shift D p q C Y a b) (ha : a ≤ 0)
    (hX : X ∈ orbit D p q C P) : Y * X ∈ orbit D p q C P := by
  induction hX using Submodule.span_induction with
  | mem X hx => exact Submodule.subset_span (Below.step h ha hx)
  | zero => rw [Matrix.mul_zero]; exact Submodule.zero_mem _
  | add _ _ _ _ h₁ h₂ => rw [Matrix.mul_add]; exact Submodule.add_mem _ h₁ h₂
  | smul c _ _ hx => rw [Matrix.mul_smul]; exact Submodule.smul_mem _ c hx

def Highest (D : Rep 𝔤 (Fin m)) (p q : Fin N → ℝ) (C : ℝ) (P : One m) : Prop :=
  ∀ ⦃X a b⦄, Shift D p q C X a b → 0 < a → X * P = 0

lemma Below.spin (h : Below D p q C P X) (hs : Splits 𝔤 p q C) (hp : Highest D p q C P)
    (hY : Y ∈ lieImage D) : Y * X ∈ orbit D p q C P := by
  induction h generalizing Y with
  | start W =>
    obtain ⟨J,_,Z,u,v,he,hz⟩ := hs D Y hY
    rw [he,Finset.sum_mul]
    refine Submodule.sum_mem _ fun j _ => ?_
    by_cases hj : u j ≤ 0
    · exact Submodule.subset_span (Below.step (hz j) hj (Below.start W))
    · rw [← Matrix.mul_assoc,hp (hz j) (lt_of_not_ge hj),Matrix.zero_mul]
      exact Submodule.zero_mem _
  | @step Z W a b hz ha _ ih =>
    have he : Y * (Z * W) = Z * (Y * W) + adM Y Z * W := by
      rw [ad_apply,Matrix.sub_mul,Matrix.mul_assoc,Matrix.mul_assoc,add_sub_cancel]
    rw [he]
    exact Submodule.add_mem _ (hz.lower ha (ih hY)) (ih (lieImage_ad hY hz.1))

lemma stable (hs : Splits 𝔤 p q C) (hp : Highest D p q C P) :
    Stable D.T (orbit D p q C P) := by
  constructor
  · intro i X hx
    induction hx using Submodule.span_induction with
    | mem X hx => exact Below.spin hx hs hp (spin_mem D i)
    | zero => rw [Matrix.mul_zero]; exact Submodule.zero_mem _
    | add _ _ _ _ h₁ h₂ => rw [Matrix.mul_add]; exact Submodule.add_mem _ h₁ h₂
    | smul c _ _ hx => rw [Matrix.mul_smul]; exact Submodule.smul_mem _ c hx
  · intro W X hx
    induction hx using Submodule.span_induction with
    | mem X hx => exact Submodule.subset_span (Below.right hx W)
    | zero => rw [Matrix.zero_mul]; exact Submodule.zero_mem _
    | add _ _ _ _ h₁ h₂ => rw [Matrix.add_mul]; exact Submodule.add_mem _ h₁ h₂
    | smul c _ _ hx => rw [Matrix.smul_mul]; exact Submodule.smul_mem _ c hx

lemma reaches (hs : Splits 𝔤 p q C) (hp : Highest D p q C P) (hn : P ≠ 0) :
    1 ∈ orbit D p q C P := by
  have ht := stable hs hp
  obtain ⟨B,hb,_,_,hc,he⟩ := ht.project D.herm
  obtain ⟨z,hz⟩ := D.irred B (fun i => (hc i).eq)
  have hx : P ∈ orbit D p q C P :=
    Submodule.subset_span (show Below D p q C P P by
      simpa only [Matrix.mul_one] using (Below.start (D:=D) (p:=p) (q:=q) (C:=C) (P:=P) 1))
  have hh := he P hx
  rw [hz,Matrix.smul_mul,Matrix.one_mul] at hh
  have h1 := smul_left_injective ℂ hn (hh.trans (one_smul ℂ P).symm)
  rwa [hz,h1,one_smul] at hb

end Gaps

end Kpz.Ballistic
