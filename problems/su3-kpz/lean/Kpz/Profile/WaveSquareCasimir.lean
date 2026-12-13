module

public import Kpz.Profile.WaveSquareQuartic

/-!
# Covariance of a centred anti-Hermitian line

The time normalisation of one line of width r is r²/(d+1).
Dividing its infinitesimal generator by the square root of this
quantity gives the traceless covariance used in the square evolution.
-/

@[expose] public section

noncomputable section

open Real Matrix MeasureTheory
open scoped ComplexConjugate

namespace Kpz.Profile.UniformColour.Certificate.Square

variable {d : ℕ}

namespace Line

abbrev M (d : ℕ) := Matrix (Fin d) (Fin d) ℂ

def scalar (d : ℕ) : ℂ := Complex.I * (√((d:ℝ)+1):ℂ)

lemma scalar_sq (d : ℕ) : scalar d * scalar d = -((d:ℂ)+1) := by
  rw [scalar,mul_mul_mul_comm,Complex.I_mul_I,neg_one_mul,← sq,← Complex.ofReal_pow,
    Real.sq_sqrt (by positivity)]
  push_cast
  rfl

def noise (x : Fin d → ℂ) : M d :=
  Matrix.of fun i j => scalar d * (entry i j x - (d:ℂ)⁻¹ * (1:M d) i j)

lemma covariance_value (i j k l : Fin d) : (1:M d) i j * (1:M d) k l =
    (if i=j then (if k=l then 1 else 0) else 0) := by
  by_cases hi : i=j <;> simp [Matrix.one_apply,hi]

end Line

open Line

namespace UnitaryLaw

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {X : Ω → Fin d → ℂ}

omit [IsProbabilityMeasure μ] in
lemma entry_bound (h : UnitaryLaw μ X) (i j : Fin d) :
    ∀ᵐ ω ∂μ, ‖entry i j (X ω)‖ ≤ 1 := by
  filter_upwards [h.unit] with ω hω
  have hv (q : Fin d) : ‖X ω q‖ ≤ 1 := by
    have hs : ‖X ω q‖^2 ≤ 1 := by simpa [Rotation.mass] using (Rotation.mass_le hω {q}).2
    nlinarith only [hs]
  rw [entry,norm_mul,RCLike.norm_conj]
  exact (mul_le_of_le_one_right (by positivity) (hv j)).trans (hv i)

lemma entry_integrable (h : UnitaryLaw μ X) (i j : Fin d) :
    Integrable (fun ω => entry i j (X ω)) μ := by
  have hm := h.measurable
  exact (integrable_const (1:ℝ)).mono' (by unfold entry; fun_prop) (h.entry_bound i j)

lemma noise_mean (h : UnitaryLaw μ X) (i j : Fin d) :
    (∫ ω, noise (X ω) i j ∂μ) = 0 := by
  simp only [noise,of_apply,integral_const_mul,integral_sub (h.entry_integrable _ _)
    (integrable_const _),h.entry_mean,integral_const,probReal_univ,one_smul,sub_self,mul_zero]

lemma product_integrable (h : UnitaryLaw μ X) (i j k l : Fin d) :
    Integrable (fun ω => entry i j (X ω) * entry k l (X ω)) μ := by
  have hm := h.measurable
  apply (integrable_const (1:ℝ)).mono' (by unfold entry; fun_prop)
  filter_upwards [h.entry_bound i j,h.entry_bound k l] with ω h₁ h₂
  rw [norm_mul]
  exact (mul_le_of_le_one_right (by positivity) h₂).trans h₁

private lemma noise_expand (x : Fin d → ℂ) (i j k l : Fin d) :
    noise x i j * noise x k l =
      -((d:ℂ)+1) * ((entry i j x * entry k l x -
        ((d:ℂ)⁻¹ * (1:M d) i j) * entry k l x) -
        ((d:ℂ)⁻¹ * (1:M d) k l) * entry i j x +
        ((d:ℂ)⁻¹ * (1:M d) i j)*((d:ℂ)⁻¹ * (1:M d) k l)) := by
  simp only [noise,of_apply]
  rw [mul_mul_mul_comm,scalar_sq]
  ring

lemma noise_integrable (h : UnitaryLaw μ X) (i j k l : Fin d) :
    Integrable (fun ω => noise (X ω) i j * noise (X ω) k l) μ := by
  simp_rw [noise_expand]
  exact ((((h.product_integrable i j k l).sub ((h.entry_integrable k l).const_mul _)).sub
    ((h.entry_integrable i j).const_mul _)).add (integrable_const _)).const_mul _

theorem noise_covariance (h : UnitaryLaw μ X) (i j k l : Fin d) :
    (∫ ω, noise (X ω) i j * noise (X ω) k l ∂μ) =
      (d:ℂ)⁻¹^2 * (1:M d) i j * (1:M d) k l - (d:ℂ)⁻¹ * (1:M d) i l * (1:M d) k j := by
  have hd : 0 < d := Fin.pos i
  have hn : (d:ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have hp : (d:ℂ)+1 ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero d)
  let a := (d:ℂ)⁻¹ * (1:M d) i j
  let b := (d:ℂ)⁻¹ * (1:M d) k l
  have ha := (h.entry_integrable k l).const_mul a
  have hb := (h.entry_integrable i j).const_mul b
  have hi := h.product_integrable i j k l
  dsimp only [a] at ha
  dsimp only [b] at hb
  simp_rw [noise_expand]
  rw [integral_const_mul,integral_add ((hi.sub' ha).sub' hb) (integrable_const _),
    integral_sub (hi.sub' ha) hb,integral_sub hi ha,integral_const_mul,integral_const_mul,
    h.entry_mean,h.entry_mean,h.entry_product,← covariance_value,← covariance_value,
    integral_const,probReal_univ,one_smul]
  field_simp
  ring

end UnitaryLaw

end Kpz.Profile.UniformColour.Certificate.Square

