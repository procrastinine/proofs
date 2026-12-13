module

public import Mbl.LateTime.Chord

/-!
# Smooth functions of the complex phases

Constants, individual phases, conjugation and the ring operations
suffice to differentiate every matrix entry of the observables below.
Our derivative is with respect to the real angular parameters in turns.
-/

@[expose] public section
noncomputable section

open UnitAddTorus Finset
open scoped ComplexConjugate

namespace Mbl.LateTime

variable {ι : Type*} [Fintype ι]

def SmoothPhase (f : UnitAddTorus ι → ℂ) : Prop :=
  Continuous f ∧ ∃ g : UnitAddTorus ι → ι → ℂ, (∀ i, Continuous (fun x => g x i)) ∧
    ∀ x z, HasDerivAt (fun t => f (x + turns t z)) (∑ i, g x i * (z i : ℂ)) 0

namespace SmoothPhase

variable {f k : UnitAddTorus ι → ℂ}

lemma const (a : ℂ) : SmoothPhase (fun _ : UnitAddTorus ι => a) := by
  refine ⟨continuous_const, fun _ _ => 0, fun _ => continuous_const, fun x z => ?_⟩
  simpa using hasDerivAt_const (𝕜 := ℝ) 0 a

lemma add (hf : SmoothPhase f) (hk : SmoothPhase k) :
    SmoothPhase (fun x => f x + k x) := by
  obtain ⟨hf,g,hg,df⟩ := hf
  obtain ⟨hk,l,hl,dk⟩ := hk
  refine ⟨hf.add hk, fun x i => g x i + l x i, fun i => (hg i).add (hl i), fun x z => ?_⟩
  simpa only [add_mul, Finset.sum_add_distrib] using! (df x z).add (dk x z)

lemma sub (hf : SmoothPhase f) (hk : SmoothPhase k) :
    SmoothPhase (fun x => f x - k x) := by
  obtain ⟨hf,g,hg,df⟩ := hf
  obtain ⟨hk,l,hl,dk⟩ := hk
  refine ⟨hf.sub hk, fun x i => g x i - l x i, fun i => (hg i).sub (hl i), fun x z => ?_⟩
  simpa only [sub_mul, Finset.sum_sub_distrib] using! (df x z).sub (dk x z)

lemma mul (hf : SmoothPhase f) (hk : SmoothPhase k) :
    SmoothPhase (fun x => f x * k x) := by
  obtain ⟨hf,g,hg,df⟩ := hf
  obtain ⟨hk,l,hl,dk⟩ := hk
  refine ⟨hf.mul hk, fun x i => g x i * k x + f x * l x i,
    fun i => ((hg i).mul hk).add (hf.mul (hl i)), fun x z => ?_⟩
  have hh := (df x z).mul (dk x z)
  rw [turns_zero, add_zero] at hh
  convert hh using 1
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

lemma adjoint (hf : SmoothPhase f) : SmoothPhase (fun x => star (f x)) := by
  obtain ⟨hf,g,hg,df⟩ := hf
  refine ⟨hf.star, fun x i => star (g x i), fun i => (hg i).star, fun x z => ?_⟩
  have hh := Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 (df x z)
  change HasDerivAt (fun t => conj (f (x + turns t z))) (conj (∑ i, g x i * ↑(z i))) 0 at hh
  simpa only [Complex.star_def, map_sum, map_mul, Complex.conj_ofReal] using! hh

lemma real (hf : SmoothPhase f) :
    ∃ g, PhaseGradient (fun x => (f x).re) g := by
  obtain ⟨hf,g,hg,df⟩ := hf
  refine ⟨fun x i => (g x i).re, Complex.continuous_re.comp hf,
    continuous_pi fun i => Complex.continuous_re.comp (hg i), fun x z => ?_⟩
  have hh := Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 (df x z)
  simpa only [Function.comp_def, Complex.reCLM_apply, Complex.re_sum, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero] using! hh

lemma sum {α : Type*} (S : Finset α) {F : α → UnitAddTorus ι → ℂ}
    (h : ∀ a, SmoothPhase (F a)) : SmoothPhase (fun x => ∑ a ∈ S, F a x) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [sum_empty]; exact const 0
  | @insert a S ha ih => simp_rw [sum_insert ha]; exact (h a).add ih

lemma coordinate (i : ι) : SmoothPhase (fun x : UnitAddTorus ι => phaseValue (x i)) := by
  classical
  let c := fun x : UnitAddTorus ι => phaseValue (x i) * Complex.I * (↑(2 * Real.pi : ℝ))
  have hc : Continuous c :=
    ((phaseValue_continuous.comp (continuous_apply i)).mul continuous_const).mul continuous_const
  refine ⟨phaseValue_continuous.comp (continuous_apply i),
    fun x j => if j = i then c x else 0, fun j => ?_, fun x z => ?_⟩
  · by_cases hj : j = i
    · simpa only [hj, ite_true] using hc
    simp only [ite_eq_right hj]
    exact continuous_const
  simp only [Pi.add_apply, turns, phaseValue_add, phaseValue_coe, ite_mul,
    zero_mul, Finset.sum_ite_eq', mem_univ, ite_true]
  have hh := (((((hasDerivAt_id' (0:ℝ)).mul_const (z i)).const_mul
    (2*Real.pi)).ofReal_comp.const_mul Complex.I).cexp).const_mul (phaseValue (x i))
  convert hh using 1
  unfold c
  simp
  ring

end SmoothPhase

end Mbl.LateTime
