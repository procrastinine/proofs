module

public import Kpz.Profile.WaveSquareInvolution

/-!
# Exact finite rotations giving the colour Ward identity

The rotation acts on any chosen colour subspace. The Cayley
parameter can be made arbitrarily small while keeping the rotation
exactly unitary. Only the two triangular ratios of the three
rectangles are needed.
-/

@[expose] public section

noncomputable section

open Matrix MeasureTheory
open scoped Matrix.Norms.Operator ComplexConjugate

namespace Kpz.Profile.UniformColour.Certificate.Square.Cauchy

variable {n : ℕ}

private lemma cayley {ε : ℝ} (he : 0 < ε) :
    ∃ z : ℂ, z ≠ 0 ∧ ‖z‖ ≤ ε ∧ conj z * z = z + conj z := by
  let t := (ε/2:ℝ)
  have ht : 0 < t := half_pos he
  have h₁ : 1 ≤ ‖1 + Complex.I * t‖ := by
    simpa using Complex.abs_re_le_norm (1 + Complex.I * t)
  have h₂ : 1 ≤ ‖1 + -Complex.I * t‖ := by
    simpa using Complex.abs_re_le_norm (1 + -Complex.I * t)
  have hn := norm_pos_iff.mp (zero_lt_one.trans_le h₁)
  have hm := norm_pos_iff.mp (zero_lt_one.trans_le h₂)
  refine ⟨2*Complex.I*t/(1+Complex.I*t),div_ne_zero (by simp [ht.ne']) hn,?_,?_⟩
  · rw [norm_div,norm_mul,norm_mul,Complex.norm_ofNat,Complex.norm_I,mul_one,
      Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht]
    exact (div_le_self (by positivity) h₁).trans_eq (by unfold t; ring)
  simp only [map_div₀,map_add,map_mul,map_one,map_ofNat,Complex.conj_I,Complex.conj_ofReal]
  have hm' : 1 - Complex.I * t ≠ 0 := by simpa [neg_mul,sub_eq_add_neg] using hm
  simp only [neg_mul,← sub_eq_add_neg]
  field_simp [hm',hn]
  ring

theorem small_turn (P : Line.M n) (hP : P.IsHermitian) (hp : P*P=P)
    {ε : ℝ} (he : 0 < ε) :
    ∃ z : ℂ, z ≠ 0 ∧ ‖z‖ ≤ ε ∧ (1 - z • P) ∈ unitary (Line.M n) := by
  obtain ⟨z,hz,hb,hc⟩ := cayley he
  refine ⟨z,hz,hb,?_⟩
  have hh : star (1 - z • P) = 1 - conj z • P := by
    rw [star_sub,star_one,star_smul,star_eq_conjTranspose,hP.eq]
    rfl
  have hq := (mul_comm z (conj z)).trans hc
  constructor <;>
    simp only [hh,mul_sub,sub_mul,mul_one,one_mul,mul_smul_comm,smul_mul_assoc,hp,
      smul_sub,smul_smul,hc,hq,add_smul] <;> abel

variable {R : Type*} [NormedRing R] [NormedAlgebra ℂ R]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

def Turns (p : Colours n R) (W : Ω → (Colours n R)ˣ) (μ : Measure Ω) : Prop :=
  ∀ U : Line.M n, U ∈ unitary (Line.M n) →
    ∃ σ τ : Ω ≃ᵐ Ω, MeasurePreserving σ μ μ ∧ MeasurePreserving τ μ μ ∧
      ∀ᵐ ω ∂μ, Inside p (↑(W (σ ω)) * ↑(W (τ ω))⁻¹) ∧
        Outside p (↑(W (σ ω)) * colour R U * ↑(W (τ ω))⁻¹)

theorem Turns.twists {p : Colours n R} {W : Ω → (Colours n R)ˣ} (h : Turns p W μ) :
    Twists (fun ω => projection p (W ω)) μ := by
  intro P hP hp ε hε
  obtain ⟨z,hz,hb,hu⟩ := small_turn P hP hp hε
  obtain ⟨σ,τ,hs,ht,hh⟩ := h _ hu
  refine ⟨z,σ,τ,hz,hb,hs,ht,?_⟩
  filter_upwards [hh] with ω hω
  rw [bottom hω.1 hω.2,map_sub,map_one,map_smul,sub_sub_cancel,
    mul_smul_comm,smul_mul_assoc]

end Kpz.Profile.UniformColour.Certificate.Square.Cauchy
