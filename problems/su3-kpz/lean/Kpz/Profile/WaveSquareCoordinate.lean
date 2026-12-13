module

public import Kpz.Profile.WaveSquareRotation
public import Kpz.Profile.WaveSquareInvariance

/-!
# Transfer across a single pair of coordinates

A unitary rotation and its version with a quarter turn of the second
coordinate pick up the two components of the same complex product.
Adding the two derivatives eliminates the phase.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Real Matrix

namespace Kpz.Profile.UniformColour.Certificate.Square

open Rotation

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {D : ℕ}
  {X : Ω → Fin D → ℂ} {x : Fin D → ℂ} {i j : Fin D} {z : ℂ} {s : Finset (Fin D)}

@[fun_prop] lemma Rotation.measurable_mass (s : Finset (Fin D)) :
    Measurable (mass s) := by unfold mass; fun_prop

lemma Rotation.mass_le (h : ∑ i, ‖x i‖^2 = 1) (s : Finset (Fin D)) :
    mass s x ∈ Icc (0:ℝ) 1 := by
  refine ⟨Finset.sum_nonneg (fun _ _ => sq_nonneg _),?_⟩
  exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s)
    (fun _ _ _ => sq_nonneg _)).trans_eq h

private lemma sizes (h : ∑ i, ‖x i‖^2 = 1) (s : Finset (Fin D))
    (hz : ‖z‖ = 1) (i j : Fin D) :
    |mass s x| ≤ 1 ∧ |mixed i j z x| ≤ 1 ∧ |change i j x| ≤ 1 := by
  have hv (l : Fin D) : ‖x l‖^2 ≤ 1 := by simpa [mass] using (mass_le h {l}).2
  have hn (l : Fin D) : ‖x l‖ ≤ 1 := by nlinarith only [hv l]
  refine ⟨by rw [abs_of_nonneg (mass_le h s).1]; exact (mass_le h s).2,?_,?_⟩
  · apply (Complex.abs_re_le_norm _).trans
    rw [norm_mul,Complex.norm_conj,norm_mul,hz,one_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hn j)).trans (hn i)
  unfold change
  exact abs_le.mpr ⟨by linarith only [hv i,sq_nonneg ‖x j‖],
    by linarith only [hv j,sq_nonneg ‖x i‖]⟩

lemma UnitaryLaw.integral (h : UnitaryLaw μ X)
    {U : Matrix (Fin D) (Fin D) ℂ} (hu : Uᴴ * U = 1)
    {f : (Fin D → ℂ) → ℝ} (hf : Measurable f) :
    (∫ ω, f (U *ᵥ X ω) ∂μ) = ∫ ω, f (X ω) ∂μ := by
  have hm := h.measurable
  have hm' : Measurable (fun ω => U *ᵥ X ω) := by
    unfold Matrix.mulVec dotProduct
    fun_prop
  rw [← integral_map hm'.aemeasurable hf.aestronglyMeasurable,
    h.rotate U hu,integral_map hm.aemeasurable hf.aestronglyMeasurable]

variable [IsProbabilityMeasure μ]

private def term (s : Finset (Fin D)) (p : ℕ) (i j : Fin D) (z : ℂ) (x : Fin D → ℂ) :=
  2*p*(mass s x)^(p-1)*(mixed i j z x)^2 + (mass s x)^p * change i j x

private lemma component (h : UnitaryLaw μ X) (hi : i ∈ s) (hj : j ∉ s)
    (hz : ‖z‖ = 1) (p : ℕ) :
    Integrable (fun ω => term s p i j z (X ω)) μ ∧
    (∫ ω, term s p i j z (X ω) ∂μ) = 0 := by
  have hm := h.measurable
  refine Rotation.invariant (S:=fun ω => mass s (X ω)) (H:=fun ω => mixed i j z (X ω))
    (Y:=fun ω => change i j (X ω)) p (by fun_prop)
    (by unfold mixed; fun_prop) (by unfold change; fun_prop)
    (h.unit.mono fun _ hω => sizes hω s hz i j) ?_
  intro t
  have hne : i ≠ j := fun he => hj (he ▸ hi)
  have hu := h.integral (U:=turn i j z t) (unitary hne hz)
    (f:=fun v => mass s v^p * mixed i j z v) (by unfold mixed; fun_prop)
  simpa only [mass_eq hi hj hz,mixed_eq hne hz] using hu

def Rotation.pair (s : Finset (Fin D)) (p : ℕ) (i j : Fin D) (x : Fin D → ℂ) :=
  (p:ℝ)*(mass s x)^(p-1)*(‖x i‖^2 * ‖x j‖^2) +
    (mass s x)^p * (‖x j‖^2 - ‖x i‖^2)

theorem UnitaryLaw.pair (h : UnitaryLaw μ X) (hi : i ∈ s) (hj : j ∉ s) (p : ℕ) :
    Integrable (fun ω => Rotation.pair s p i j (X ω)) μ ∧
    (∫ ω, Rotation.pair s p i j (X ω) ∂μ) = 0 := by
  obtain ⟨h1,he⟩ := component h hi hj (norm_one (α:=ℂ)) p
  obtain ⟨h2,hf⟩ := component h hi hj Complex.norm_I p
  have hv : (fun ω => Rotation.pair s p i j (X ω)) =
      fun ω => (term s p i j 1 (X ω) + term s p i j Complex.I (X ω))/2 := by
    ext ω
    unfold Rotation.pair term change
    rw [← components i j]
    ring
  rw [hv]
  refine ⟨(h1.add h2).div_const _,?_⟩
  rw [integral_div,integral_add h1 h2,he,hf]
  norm_num

end Kpz.Profile.UniformColour.Certificate.Square
