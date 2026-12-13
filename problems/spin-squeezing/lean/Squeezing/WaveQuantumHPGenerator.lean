module

public import Squeezing.WaveQuantumHPBond

@[expose] public section

/-!
# The auxiliary Schrödinger equation in the number basis
-/

noncomputable section
namespace Squeezing.WaveQuantum
open Finset

namespace Spin
open scoped InnerProductSpace ENNReal
open Complex (I)
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {ι : Type*} {e : HilbertBasis (Config ι) ℂ E}
variable {A B : Observable ι ℂ} {X Y : E →L[ℂ] E} {K : ℝ}

namespace HP
variable {i j : ι} {α β : ℕ → ℕ} {f g : ℕ → ℝ} {M : ℕ}

variable {u v : Config ι → ℂ} {a b L R : ℝ} {k r : ℕ}

variable {l : ι} {w : Config ι → ℝ} {c d : ℝ}

variable {J U : ℝ}

variable [Fintype ι] {S : Spins ι (E →L[ℂ] E)} {x y p q : E}
variable {D Z : ι → ι → ℝ}

section
variable {T : Type*} [Ring T] [Algebra ℂ T]

omit [Fintype ι] in
theorem generator_bond (s : ℝ) (S : Spins ι T) (i j : ι) (J U : ℝ) :
    (-(s:ℂ)*I/2) • ((J:ℂ) • (S i .x*S j .x) + (J:ℂ) • (S i .y*S j .y) +
      (U:ℂ) • (S i .z*S j .z)) = I • xxzBond s S i j J U := by
  simp only [xxzBond,Complex.ofReal_div,Complex.ofReal_neg,Complex.ofReal_ofNat]
  module

theorem generator_sum (s : ℝ) (S : Spins ι T) (D Z : ι → ι → ℝ) :
    generator s (xxz D Z) S = I • (∑ i, ∑ j, xxzBond s S i j (D i j) (Z i j)) := by
  simp only [generator,layer,component,xxz,←sum_add_distrib,smul_sum,generator_bond]

end

omit [Fintype ι] in
theorem coeff_sum {κ : Type*} (e : HilbertBasis (Config ι) ℂ E) (T : Finset κ) (f : κ → E) :
    coeff e (∑ i ∈ T, f i) = ∑ i ∈ T, coeff e (f i) := by
  funext m
  simp only [coeff,inner_sum,Finset.sum_apply]

omit [Fintype ι] in
theorem coeff_smul (e : HilbertBasis (Config ι) ℂ E) (z : ℂ) (x : E) :
    coeff e (z • x) = z • coeff e x := funext fun _ => inner_smul_right _ _ _

omit [Fintype ι] in
theorem coeff_sub (e : HilbertBasis (Config ι) ℂ E) (x y : E) :
    coeff e (x-y) = coeff e x - coeff e y := funext fun _ => inner_sub_right _ _ _

omit [Fintype ι] in
theorem coeff_neg (e : HilbertBasis (Config ι) ℂ E) (x : E) :
    coeff e (-x) = -coeff e x := funext fun _ => inner_neg_right _ _

def auxEnergy (M : ℕ) (R : ℝ) (r : ℕ) (D Z : ι → ι → ℝ) :=
  ∑ i, ∑ j, auxiliary M R r i j (D i j) (Z i j)

def errorAction (M : ℕ) (R : ℝ) (r : ℕ) (D Z : ι → ι → ℝ) (i j : ι) :=
  residual i j R r (raw M i j (D i j) (Z i j))

theorem Representation.drift (h : Representation M e S) (hm : 0 < M) {Q : ι → ι → E}
    (hQ : ∀ i j, coeff e (Q i j) = -errorAction M R r D Z i j (coeff e x)) :
    coeff e (Spin.drift (generator (size M) (xxz D Z) S) x Q) =
      (-I) • (auxEnergy M R r D Z (coeff e x)) := by
  rw [Spin.drift,generator_sum,coeff_sub,coeff_smul,coeff_neg,smul_apply,coeff_smul]
  simp only [sum_apply,coeff_sum,hQ,(h.bond _ _ _ _ x),auxEnergy,
    LinearMap.sum_apply,auxiliary_formula hm,LinearMap.sub_apply,errorAction,
    sum_sub_distrib,sum_neg_distrib,smul_neg,neg_smul,smul_sub,neg_sub_neg]

/-- A number-basis form of the differential equation. The constant
subtracted from the harmonic Hamiltonian appears in `firstOrder`. -/
def Equation (M : ℕ) (R : ℝ) (r : ℕ) (D Z : ι → ι → ℝ)
    (e : HilbertBasis (Config ι) ℂ E) (v : ℝ → E) (t : ℝ) :=
  ∃ y, HasDerivAt v y t ∧ coeff e y = (-I) • (auxEnergy M R r D Z (coeff e (v t)))

theorem Equation.deriv {t : ℝ} {v : ℝ → E}
    (h : Equation M R r D Z e v t) (hs : Representation M e S) (hm : 0 < M)
    {Q : ι → ι → E} (hQ : ∀ i j, coeff e (Q i j) = -errorAction M R r D Z i j (coeff e (v t))) :
    HasDerivAt v (Spin.drift (generator (size M) (xxz D Z) S) (v t) Q) t := by
  obtain ⟨y,hy,he⟩ := h
  rw [←coeff_injective e (he.trans (hs.drift hm hQ).symm)]
  exact hy

end HP
end Spin
end Squeezing.WaveQuantum
