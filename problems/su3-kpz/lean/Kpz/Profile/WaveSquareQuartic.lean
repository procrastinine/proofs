module

public import Kpz.Profile.WaveSquarePhases

/-!
# Fourth moments of a Haar direction

The coordinate transfer identity gives the two diagonal moments.
Together with the quarter turns this yields the covariance tensor
of a uniform complex line in every dimension.
-/

@[expose] public section

noncomputable section

open MeasureTheory Matrix
open scoped ComplexConjugate

namespace Kpz.Profile.UniformColour.Certificate.Square.UnitaryLaw

open Line

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {X : Ω → Fin d → ℂ}

lemma coordinate (h : UnitaryLaw μ X) (i : Fin d) :
    BetaLaw μ (fun ω => ‖X ω i‖^2) 1 d := by
  simpa using BetaLaw.of_unitary h {i} (by simp)

lemma norm_mass_integrable (h : UnitaryLaw μ X) (i j : Fin d) :
    Integrable (fun ω => ‖X ω i‖^2 * ‖X ω j‖^2) μ := by
  have hm := h.measurable
  apply (integrable_const (1:ℝ)).mono' (by fun_prop)
  filter_upwards [h.unit] with ω hω
  have hh (k : Fin d) : ‖X ω k‖^2 ≤ 1 :=
    by simpa [Rotation.mass] using (Rotation.mass_le hω {k}).2
  rw [Real.norm_of_nonneg (by positivity)]
  exact (mul_le_of_le_one_right (by positivity) (hh j)).trans (hh i)

lemma coordinate_product (h : UnitaryLaw μ X) (i j : Fin d) :
    (∫ ω, ‖X ω i‖^2 * ‖X ω j‖^2 ∂μ) =
      (if i=j then 2 else 1) / (d*((d:ℝ)+1)) := by
  have hs := (h.coordinate i).square
  simp only [Nat.cast_one,one_mul,one_add_one_eq_two] at hs
  by_cases he : i = j
  · subst j
    simp only [ite_true,← sq,hs]
  have hp := (h.pair (Finset.mem_singleton_self i) (by simpa using Ne.symm he :
    j ∉ ({i}:Finset (Fin d))) 1).2
  have heq (x : Fin d → ℂ) : Rotation.pair {i} 1 i j x =
      2*(‖x i‖^2 * ‖x j‖^2) - (‖x i‖^2)^2 := by
    simp [Rotation.pair,Rotation.mass]
    ring
  simp_rw [heq] at hp
  have hi : Integrable (fun ω => (‖X ω i‖^2)^2) μ :=
    by simpa only [sq] using h.norm_mass_integrable i i
  rw [integral_sub ((h.norm_mass_integrable i j).const_mul _) hi,integral_const_mul,hs] at hp
  rw [ite_eq_right he]
  simp only [div_eq_mul_inv] at hp ⊢
  linarith only [hp]

lemma entry_mean (h : UnitaryLaw μ X) (i j : Fin d) :
    (∫ ω, entry i j (X ω) ∂μ) = (d:ℂ)⁻¹ * (1 : Matrix (Fin d) (Fin d) ℂ) i j := by
  by_cases hi : i = j
  · subst j
    simp_rw [diagonal_entry,← Complex.ofReal_pow,integral_complex_ofReal]
    simp [(h.coordinate i).mean]
  rw [h.entry_zero hi,one_apply_ne hi,mul_zero]

lemma diagonal_product (h : UnitaryLaw μ X) (i k : Fin d) :
    (∫ ω, entry i i (X ω) * entry k k (X ω) ∂μ) =
      (if i=k then 2 else 1) / (d*((d:ℂ)+1)) := by
  simp_rw [diagonal_entry,← Complex.ofReal_pow,← Complex.ofReal_mul,integral_complex_ofReal]
  rw [h.coordinate_product]
  split <;> push_cast <;> rfl

theorem entry_product (h : UnitaryLaw μ X) (i j k l : Fin d) :
    (∫ ω, entry i j (X ω) * entry k l (X ω) ∂μ) =
      (if i=j then (if k=l then 1 else 0) else 0) / (d*((d:ℂ)+1)) +
      (if i=l then (if k=j then 1 else 0) else 0) / (d*((d:ℂ)+1)) := by
  by_cases hij : i = j
  · subst j
    by_cases hkl : k = l
    · subst l
      rw [h.diagonal_product]
      by_cases hik : i = k
      · subst k
        simp only [ite_true]
        ring
      simp [hik]
    rw [h.diagonal_zero i hkl]
    by_cases hil : i = l
    · subst l
      simp [hkl]
    simp [hkl,hil]
  by_cases hil : i = l
  · subst l
    have hv (x : Fin d → ℂ) : entry i j x * entry k i x = entry i i x * entry k j x := by
      unfold entry
      ring
    simp_rw [hv]
    by_cases hk : k = j
    · subst k
      simp [h.diagonal_product,hij]
    simp [h.diagonal_zero i hk,hij,hk]
  simp [h.mixed_zero (k:=k) hij hil,hij,hil]

end Kpz.Profile.UniformColour.Certificate.Square.UnitaryLaw


