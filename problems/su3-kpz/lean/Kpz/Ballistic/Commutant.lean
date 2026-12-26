import Kpz.Ballistic.Expansion

/-!
# Detecting a scalar commutant at large parameter

Subtract one diagonal entry to remove scalar matrices. The desired
condition is then injectivity on a fixed subspace. Injectivity there
persists under small changes in the matrix that defines the commutator.
-/

noncomputable section

open Matrix Finset Filter Kpz.Lax Kpz.LaxFamily Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.ThermalState
open Kpz.ThermalState.Block Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.ThermalCurrent
open scoped Matrix.Norms.L2Operator Topology InnerProductSpace ComplexConjugate Kronecker

namespace Kpz.Ballistic

variable {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] {d m n : ℕ} [NeZero d]
open Kpz.ThermalDefect Kpz.Yangian
variable {η : Bond d} {β : ℝ} {ψ q : One d} {X E : Term α d} {b : Bool}
variable {R : Gate α d} {Q P : Matrix α α ℂ}
variable {F : ℝ → Gate α d} {u : ℝ}
variable {τ : Matrix α α ℂ}

namespace Detects

variable (τ : Matrix α α ℂ) (i : α)

def domain : Submodule ℂ (Matrix α α ℂ) where
  carrier := {A | Commute A τ ∧ A i i = 0}
  zero_mem' := ⟨Commute.zero_left _,rfl⟩
  add_mem' := fun ha hb => ⟨Commute.add_left ha.1 hb.1,by rw [Matrix.add_apply,ha.2,hb.2,zero_add]⟩
  smul_mem' := fun c _ ha => ⟨Commute.smul_left ha.1 c,by rw [Matrix.smul_apply,ha.2,smul_zero]⟩

def test (X : Term α d) : domain τ i →L[ℂ] Term α d :=
  ((adM X).comp ((auxHom α (Fin d)).toLinearMap.comp
    (domain τ i).subtype)).toContinuousLinearMap

omit [Nonempty α] [NeZero d] in
lemma zero_iff (X : Term α d) (A : domain τ i) :
    test τ i X A = 0 ↔ Commute X (auxHom α _ A.val) :=
  sub_eq_zero

variable {τ}

omit [Nonempty α] [NeZero d] in
lemma injective (h : Detects τ X) : Function.Injective (test τ i X) := by
  rw [injective_iff_map_eq_zero]
  intro A ha
  obtain ⟨z,hz⟩ := h A A.2.1 ((zero_iff _ _ _ _).1 ha)
  have h0 := A.2.2
  rw [hz,Matrix.smul_apply,Matrix.one_apply_eq,smul_eq_mul,mul_one] at h0
  exact Subtype.ext (hz.trans (by rw [h0,zero_smul]; rfl))

omit [Nonempty α] [NeZero d] in
lemma of_injective (h : Function.Injective (test τ i X)) : Detects τ X := by
  intro A ha hc
  let B : domain τ i := ⟨A - A i i • 1,ha.sub_left ((Commute.one_left _).smul_left _),
    by rw [Matrix.sub_apply,Matrix.smul_apply,Matrix.one_apply_eq,smul_eq_mul,mul_one,sub_self]⟩
  have hb : test τ i X B = 0 := by
    apply (zero_iff _ _ _ _).2
    change Commute X (auxHom α _ (A - A i i • 1))
    rw [map_sub,map_smul,map_one]
    exact hc.sub_right ((Commute.one_right _).smul_right _)
  exact ⟨A i i,sub_eq_zero.mp (congrArg Subtype.val (h (hb.trans (map_zero _).symm)))⟩

omit [NeZero d] in
lemma eventually (h : Detects τ X) {Y : ℝ → Term α d} (hy : Tendsto Y atTop (𝓝 X)) :
    ∀ᶠ u in atTop, Detects τ (Y u) := by
  let a := Classical.arbitrary α
  have hc : Continuous (test (d:=d) τ a) := by
    rw [continuous_clm_apply]
    intro A
    let B := auxHom α (Fin d) A.val
    change Continuous (fun X : Term α d => X * B - B * X)
    exact (continuous_id.mul continuous_const).sub (continuous_const.mul continuous_id)
  have ht := (hc.tendsto X).comp hy
  filter_upwards [ht.eventually (ContinuousLinearMap.isOpen_injective.eventually_mem
    (h.injective a))] with u hu
  exact of_injective a hu

end Detects

variable {S : Term α d}

namespace Expansion

variable (a : Expansion F S X)

include a

omit [Nonempty α] [NeZero d] in
lemma coefficient :
    Tendsto (fun u => u • (gateFn F u - S)) atTop (𝓝 (Complex.I • (S * X))) := by
  have ht := (hasDerivAt_iff_tendsto_slope_zero.mp a.first).comp
    (tendsto_inv_atTop_nhdsGT_zero.mono_right (nhdsGT_le_nhdsNE _))
  refine ht.congr' ?_
  filter_upwards [a.same] with u hu
  simp only [Function.comp_apply,inv_inv,zero_add,a.base,hu]

omit [NeZero d] in
theorem even_simple (hx : Detects τ X)
    (hs : ∀ Z, Commute Z τ → Commute S (auxHom α _ Z)) :
    ∀ᶠ u in atTop, EvenSimple τ (F u) := by
  have hh : Detects τ (Complex.I • (S * X)) := by
    intro Z hz hc
    apply hx Z hz
    have ht := congrArg (fun Y => Sᴴ * ((-Complex.I) • Y)) hc.eq
    simp only [Matrix.smul_mul,Matrix.mul_smul,smul_smul,neg_mul,Complex.I_mul_I,
      neg_neg,one_smul,← Matrix.mul_assoc,a.unit,Matrix.one_mul] at ht
    have ha := (hs Z hz).eq
    rw [Matrix.mul_assoc Sᴴ _ S,← ha,← Matrix.mul_assoc,a.unit,Matrix.one_mul] at ht
    exact ht
  filter_upwards [hh.eventually a.coefficient] with u hu Z hz hc
  exact hu Z hz ((hc.sub_left (hs Z hz)).smul_left u)

omit [NeZero d] in
omit a in
lemma simple (a : Expansion F 1 X) (hx : Detects 1 X) :
    ∀ᶠ u in atTop, Simple (F u) := by
  filter_upwards [a.even_simple hx (fun _ _ => Commute.one_left _)] with u hu A ha
  exact hu A (Commute.one_right _) ha

end Expansion


end Kpz.Ballistic
