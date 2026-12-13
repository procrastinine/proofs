module

public import Kpz.Profile.WaveSquareUnitary

/-!
# Entries of a Haar line projection

Rotation of one coordinate by a quarter turn forces the first and
second products of entries to vanish unless the lists of row and
column indices agree up to order.
-/

@[expose] public section

noncomputable section

open MeasureTheory Matrix
open scoped ComplexConjugate

namespace Kpz.Profile.UniformColour.Certificate.Square

variable {d : ℕ}

namespace Line

def entry (i j : Fin d) (x : Fin d → ℂ) := x i * conj (x j)

lemma diagonal_entry (i : Fin d) (x : Fin d → ℂ) : entry i i x = (‖x i‖:ℂ)^2 :=
  Complex.mul_conj' _

def twist (i : Fin d) (k : Fin d) := if k = i then Complex.I else 1

def turned (i : Fin d) (x : Fin d → ℂ) (k : Fin d) := twist i k * x k

lemma twist_unit (i : Fin d) : (diagonal (twist i))ᴴ * diagonal (twist i) = 1 := by
  rw [diagonal_conjTranspose,diagonal_mul_diagonal]
  ext j k : 1
  by_cases he : j = k
  · subst k
    simp only [diagonal_apply_eq,one_apply_eq,twist]
    split <;> rename_i h <;> simp [twist,h]
  rw [diagonal_apply_ne _ he,one_apply_ne he]

lemma turned_mul (i : Fin d) (x : Fin d → ℂ) :
    diagonal (twist i) *ᵥ x = turned i x := by
  funext k
  rw [mulVec_diagonal]
  rfl

lemma turned_same (i j : Fin d) (x : Fin d → ℂ) :
    entry i i (turned j x) = entry i i x := by
  simp only [diagonal_entry,turned,norm_mul,twist]
  split <;> simp

lemma turned_first {i j : Fin d} (h : i ≠ j) (x : Fin d → ℂ) :
    entry i j (turned i x) = Complex.I * entry i j x := by
  simp [entry,turned,twist,h.symm,mul_assoc]

end Line

open Line

namespace UnitaryLaw

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → Fin d → ℂ}

lemma twist_zero (h : UnitaryLaw μ X) (i : Fin d) (f : (Fin d → ℂ) → ℂ) (hf : Measurable f)
    (z : ℂ) (hz : z ≠ 1) (he : ∀ x, f (turned i x) = z * f x) :
    (∫ ω, f (X ω) ∂μ) = 0 := by
  have hm := h.measurable
  have hm' : Measurable (fun ω => turned i (X ω)) := by
    unfold turned
    fun_prop
  have hr := h.rotate _ (twist_unit i)
  simp only [turned_mul] at hr
  have hh : z * (∫ ω, f (X ω) ∂μ) = ∫ ω, f (X ω) ∂μ := by
    simp_rw [← integral_const_mul,← he]
    rw [← integral_map hm'.aemeasurable hf.aestronglyMeasurable,hr,
      integral_map hm.aemeasurable hf.aestronglyMeasurable]
  exact (mul_eq_zero.mp (show (z-1) * (∫ ω, f (X ω) ∂μ) = 0 by
    rw [sub_mul,one_mul,hh,sub_self])).resolve_left (sub_ne_zero.mpr hz)

private lemma i_ne_one : Complex.I ≠ 1 := by
  intro he
  have hh := congrArg Complex.im he
  simp at hh

lemma entry_zero (h : UnitaryLaw μ X) {i j : Fin d} (hne : i ≠ j) :
    (∫ ω, entry i j (X ω) ∂μ) = 0 :=
  h.twist_zero i (entry i j) (by unfold entry; fun_prop) _ i_ne_one (turned_first hne)

lemma diagonal_zero (h : UnitaryLaw μ X) (i : Fin d) {k l : Fin d} (hne : k ≠ l) :
    (∫ ω, entry i i (X ω) * entry k l (X ω) ∂μ) = 0 := by
  apply h.twist_zero k (fun x => entry i i x * entry k l x)
    (by unfold entry; fun_prop) _ i_ne_one
  intro x
  rw [turned_same,turned_first hne]
  ring

lemma mixed_zero (h : UnitaryLaw μ X) {i j k l : Fin d} (hij : i ≠ j) (hil : i ≠ l) :
    (∫ ω, entry i j (X ω) * entry k l (X ω) ∂μ) = 0 := by
  let f := fun x => entry i j x * entry k l x
  have hf : Measurable f := by unfold f entry; fun_prop
  by_cases hk : k = i
  · subst k
    apply h.twist_zero i f hf (-1) (by norm_num)
    intro x
    dsimp only [f]
    rw [turned_first hij,turned_first hil]
    linear_combination entry i j x * entry i l x * Complex.I_mul_I
  apply h.twist_zero i f hf _ i_ne_one
  intro x
  have hkl : entry k l (turned i x) = entry k l x := by simp [entry,turned,twist,hk,hil.symm]
  dsimp only [f]
  rw [turned_first hij,hkl,mul_assoc]

end UnitaryLaw

end Kpz.Profile.UniformColour.Certificate.Square

