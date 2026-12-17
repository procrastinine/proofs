import Kpz.ThermalRegister.CurrentUniform
import Kpz.ThermalRegister.CurrentApproximation

/-!
# Expansion in the inverse scaled rapidity

Putting t = s/u leaves a leading skew-adjoint coefficient independent
of u. The normalization changes the constant coefficient by O(t²).
All bounds include the commutators needed for a second difference.
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Kpz.Rows.Finite
open Kpz.ThermalVertex Kpz.ThermalCurrent.Sparse
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.ThermalRegister.Response

variable {N d n : ℕ} {G : LieAlg N} {α : Type} [Fintype α] [DecidableEq α]
    {V : Rep G (Fin d)} {i : Fin n} {M : Joint α d n} {E : Finset (Fin n)}

open Kpz.ThermalCurrent.Quadratic

variable {s : ℕ} {h u t C : ℝ} (P : Quadratic V α s h)

def leading : PairM α (Fin d) := Complex.I • P.scaled false

def residual : PairM α (Fin d) := P.even - Complex.I • P.scaled true

lemma leading_star : (leading P)ᴴ = -leading P := by
  simp only [leading,scaled,Bool.false_eq_true,ite_false,conjTranspose_smul,
    P.hermW,Complex.star_def,Complex.conj_I,neg_smul,map_inv₀,map_natCast]

lemma gate_decomposition (hs : 1 ≤ s) (hu : 0 < u) :
    (P.gate u).R - 1 - (((s:ℝ)/u : ℝ):ℂ) • leading P =
      (((u^2 / r s h u - 1:ℝ):ℂ)) •
        ((1 : PairM α (Fin d)) + (((s:ℝ)/u : ℝ):ℂ) • leading P) +
      ((((s:ℝ)^2 / r s h u:ℝ):ℂ)) • residual P := by
  have hs' : (s:ℂ) ≠ 0 := by exact_mod_cast (Nat.one_le_iff_ne_zero.mp hs)
  have hu' : (u:ℂ) ≠ 0 := by exact_mod_cast hu.ne'
  have h₁ : ((u:ℂ)^2 / r s h u) * ((s:ℂ) / (u:ℂ)) * (s:ℂ)⁻¹ =
      (u:ℂ) / r s h u := by field_simp
  have h₂ : ((s:ℂ)^2 / r s h u) * ((s:ℂ)^2)⁻¹ = (r s h u:ℂ)⁻¹ := by field_simp
  simp only [gate,L,leading,residual,scaled,even,Quadratic.C,Bool.false_eq_true,
    ite_true,ite_false,Complex.ofReal_div,Complex.ofReal_natCast,Complex.ofReal_sub,
    Complex.ofReal_pow,Complex.ofReal_one]
  linear_combination (norm := module) -(Complex.I*h₁) • P.W -
    h₂ • (((c s h : ℂ) • (1 : PairM α (Fin d)) - (1/2:ℂ) • P.W^2) - Complex.I • P.Y)

lemma norm_coefficients (hh : 0 < h) (hs : 1 ≤ s) (hu : 0 < u) :
    ‖((u^2 / r s h u - 1 : ℝ) : ℂ)‖ ≤ size h * ((s:ℝ)/u)^2 ∧
    ‖(((s:ℝ)^2 / r s h u : ℝ) : ℂ)‖ ≤ ((s:ℝ)/u)^2 := by
  have hr := r_pos s hh u
  have hl : u^2 ≤ r s h u := by linarith [r_lower s h u,width_sub_pos s hh]
  have hc : 0 ≤ c s h := by unfold c; positivity
  have he : r s h u ≤ u^2 + c s h := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [r_sq]
    unfold c
    nlinarith [sq_nonneg (width s h * (h/6))]
  rw [Complex.norm_real,Complex.norm_real, Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonpos (sub_nonpos.mpr ((div_le_one hr).mpr hl)),
    abs_of_nonneg (by positivity : 0 ≤ (s:ℝ)^2/r s h u),div_pow]
  have hq := div_le_div_of_nonneg_left (sq_nonneg (s:ℝ)) (by positivity : 0 < u^2) hl
  refine ⟨?_,hq⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hq (size_pos hh).le)
  rw [neg_sub,← mul_div_assoc,sub_le_iff_le_add,← add_div,le_div_iff₀ hr,one_mul]
  linarith [c_le hh hs]

variable [Nonempty α] {P}

lemma uniform.leading_entries (hp : uniform P C) (hc : 0 ≤ C) (hs : 1 ≤ s) :
    Entries (alphabet P) (s:ℝ)⁻¹ (leading P) (linear_cost V h C) := by
  simpa only [Complex.norm_I,one_mul] using! (hp.scaled hc hs false).smul Complex.I

lemma uniform.residual_entries (hp : uniform P C) (hc : 0 ≤ C) (hs : 1 ≤ s) :
    Entries (alphabet P) (s:ℝ)⁻¹ (residual P) (even_cost V h C + linear_cost V h C) := by
  simpa only [Complex.norm_I,one_mul] using!
    (hp.even hc hs).sub ((hp.scaled hc hs true).smul Complex.I)

/-- Both estimates use one constant for all sufficiently large positive
rapidities. In fact it suffices to take u at least s. -/
theorem expansions [NeZero d] (hv : 0 < V.cT) (hh : 0 < h) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]
      {s : ℕ} (P : Quadratic V α s h), 1 ≤ s → ∀ u : ℝ, (s:ℝ) ≤ u →
        Expansion (alphabet P) (s:ℝ)⁻¹ ((s:ℝ)/u) D (P.gate u) (leading P) := by
  obtain ⟨C,hC,hp⟩ := controlled hv hh
  have hc : 0 ≤ C := zero_le_one.trans hC
  let A := linear_cost V h C
  let B := even_cost V h C + A
  let D := 1 + A + size h * (1+A) + B
  have ha : 0 ≤ A := linear_nonneg V hh hc
  have hb : 0 ≤ B := add_nonneg (even_nonneg V hh hc) ha
  have hw := size_pos hh
  have hD : 1 ≤ D := by unfold D; nlinarith
  refine ⟨D,hD,?_⟩
  intro α _ _ _ s P hs u hu
  have he : 0 ≤ (s:ℝ)⁻¹ := by positivity
  have hs' : 0 < (s:ℝ) := by exact_mod_cast hs
  have hu' := hs'.trans_le hu
  have ht := (div_le_one hu').mpr hu
  have h₁ := (hp P hs).leading_entries hc hs
  have h₂ := (hp P hs).residual_entries hc hs
  refine ⟨alphabet_herm P,he,by positivity,ht,hD,leading_star P,
    h₁.mono he (show A ≤ D by unfold D; nlinarith),?_⟩
  have h₃ : Entries (alphabet P) (s:ℝ)⁻¹ ((((s:ℝ)/u : ℝ):ℂ) • leading P) A := by
    apply (h₁.smul _).mono he
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ (s:ℝ)/u)]
    exact mul_le_of_le_one_left ha ht
  obtain ⟨hl,hr⟩ := norm_coefficients hh hs hu'
  rw [gate_decomposition _ hs hu']
  refine ((((Entries.one he).add h₃).scale he hl (by positivity)).add
    (h₂.scale he hr hb)).mono he ?_
  change size h * _ * (1+A) + _ * B ≤ D * _
  have hz := mul_nonneg (show 0 ≤ 1+A by positivity) (sq_nonneg ((s:ℝ)/u))
  unfold D
  linarith

end Kpz.ThermalRegister.Response

