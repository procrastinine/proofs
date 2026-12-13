module

public import Squeezing.WardResponse

@[expose] public section

/-!
# The largest response to a family of fields

Each source has a coefficient vector a, such as a vector of fields
on the bonds of a lattice. It suffices to test unit coefficient vectors
and bounded tangent vectors orthogonal to the ground state.
-/

noncomputable section
namespace Squeezing.Ward
open GuardHilbert TowerIdentity Filter
open scoped InnerProductSpace Topology

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]

/-- A homogeneous family of centered Hermitian fields. -/
structure Sources (Z : A → V →L[ℂ] V) (ψ : V) (L : ℝ) : Prop where
  symmetric : ∀ a, (Z a).toLinearMap.IsSymmetric
  centered : ∀ a, inner ℂ ψ (Z a ψ) = 0
  homogeneous : ∀ (t : ℝ) a, Z (t • a) = (t : ℂ) • Z a
  bounded : ∀ a, ‖Z a‖ ≤ L*‖a‖
  nonneg : 0 ≤ L

/-- A common bound for all source directions. -/
def ResponseBound (H : V →L[ℂ] V) (Z : A → V →L[ℂ] V) (E : ℝ) (ψ : V) (S : ℝ) : Prop :=
  0 ≤ S ∧ ∀ a z, response H (Z a) E ψ z ≤ S*‖a‖^2

variable {H : V →L[ℂ] V} {Z : A → V →L[ℂ] V} {ψ : V} {E S L Δ : ℝ}

theorem Sources.bound_unit (s : Sources Z ψ L) (g : Ground H E ψ)
    (gap : Gap H E ψ Δ) {a : A} (ha : ‖a‖ = 1)
    {z : V} (hz : inner ℂ ψ z = 0) :
    response H (Z a) E ψ z ≤ 2 * L * ‖z‖ - Δ*‖z‖^2 := by
  have hc : (inner ℂ z (Z a ψ)).re ≤ L * ‖z‖ := calc
    _ ≤ ‖inner ℂ z (Z a ψ)‖ := Complex.re_le_norm _
    _ ≤ ‖z‖ * ‖Z a ψ‖ := norm_inner_le_norm _ _
    _ ≤ ‖z‖ * (‖Z a‖ * ‖ψ‖) := by gcongr; exact (Z a).le_opNorm _
    _ ≤ ‖z‖ * (L*‖a‖ * ‖ψ‖) := by gcongr; exact s.bounded a
    _ = _ := by rw [g.unit, ha]; ring
  rw [response]
  linarith [gap z hz]

theorem Sources.scale (s : Sources Z ψ L) (H : V →L[ℂ] V) (E : ℝ)
    (t : ℝ) (a : A) (z : V) :
    response H (Z (t • a)) E ψ ((t : ℂ) • z) = t^2 * response H (Z a) E ψ z := by
  rw [response, response, s.homogeneous, scaled_form]
  simp only [smul_apply, inner_smul_left, inner_smul_right,
    Complex.conj_ofReal, Complex.re_ofReal_mul]
  ring

/-- Restricting the tests to a bounded set costs no loss in the bound. -/
theorem response_of_unit (s : Sources Z ψ L) (g : Ground H E ψ)
    (hΔ : 0 < Δ) (gap : Gap H E ψ Δ) (hS : 0 ≤ S)
    (ht : ∀ a : A, ‖a‖ = 1 → ∀ z : V, inner ℂ ψ z = 0 → ‖z‖ ≤ 2*L/Δ →
      response H (Z a) E ψ z ≤ S) : ResponseBound H Z E ψ S := by
  have hu (a : A) (ha : ‖a‖ = 1) (v : V) : response H (Z a) E ψ v ≤ S := by
    obtain ⟨w, hw, he⟩ := response_orthogonal g (s.centered a) v
    rw [he]
    by_cases hb : ‖w‖ ≤ 2*L/Δ
    · exact ht a ha w hw hb
    refine (s.bound_unit g gap ha hw).trans ?_
    have h := (div_lt_iff₀ hΔ).mp (lt_of_not_ge hb)
    nlinarith [mul_le_mul_of_nonneg_right h.le (norm_nonneg w)]
  refine ⟨hS, fun a z => ?_⟩
  by_cases ha : a = 0
  · have h0 : Z (0 : A) = 0 := by simpa using! s.homogeneous 0 0
    rw [ha, h0, response, above_form]
    simpa using! sub_nonneg.mpr (g.minimum z)
  have hn : 0 < ‖a‖ := norm_pos_iff.mpr ha
  let b := ‖a‖⁻¹ • a
  have hb : ‖b‖ = 1 := by
    unfold b
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    exact inv_mul_cancel₀ hn.ne'
  let w := ((‖a‖ : ℂ)⁻¹) • z
  have h' := mul_le_mul_of_nonneg_left (hu b hb w) (sq_nonneg ‖a‖)
  have hab : ‖a‖ • b = a := smul_inv_smul₀ hn.ne' a
  have hw : (‖a‖ : ℂ) • w = z := smul_inv_smul₀ (by exact_mod_cast hn.ne') z
  rwa [← s.scale, hab, hw, mul_comm _ S] at h'

theorem coarse_response (s : Sources Z ψ L) (g : Ground H E ψ)
    (hΔ : 0 < Δ) (gap : Gap H E ψ Δ) :
    ResponseBound H Z E ψ (L^2/Δ) := by
  refine response_of_unit s g hΔ gap (by positivity) ?_
  intro a ha z hz _
  refine (s.bound_unit g gap ha hz).trans ?_
  apply (le_div_iff₀ hΔ).mpr
  nlinarith only [sq_nonneg (Δ*‖z‖-L)]

/-- There is a sharp bound even when no maximizing direction is available. -/
theorem optimal_response (s : Sources Z ψ L) (g : Ground H E ψ)
    (hΔ : 0 < Δ) (gap : Gap H E ψ Δ) :
    ∃ S : ℝ, ResponseBound H Z E ψ S ∧ ∀ T, ResponseBound H Z E ψ T → S ≤ T := by
  let B := {t | ResponseBound H Z E ψ t}
  have hn : B.Nonempty := ⟨_, coarse_response s g hΔ gap⟩
  have hl : ∀ t ∈ B, 0 ≤ t := fun _ h => h.1
  refine ⟨sInf B, ⟨le_csInf hn hl, fun a z => ?_⟩, fun T hT => csInf_le ⟨0, hl⟩ hT⟩
  by_cases h : ‖a‖^2 = 0
  · obtain ⟨t, ht⟩ := hn
    simpa [h] using! ht.2 a z
  have hp := lt_of_le_of_ne (sq_nonneg ‖a‖) (Ne.symm h)
  apply (div_le_iff₀ hp).mp
  exact le_csInf hn (fun t ht => (div_le_iff₀ hp).mpr (ht.2 a z))

theorem ResponseBound.susceptibility (hr : ResponseBound H Z E ψ S)
    (s : Sources Z ψ L) (g : Ground H E ψ) (hΔ : 0 < Δ) (gap : Gap H E ψ Δ) (a : A) :
    SusceptibilityBound H (Z a) E (2*(S*‖a‖^2)) :=
  susceptibility_of_response g (s.symmetric a) (s.centered a) hΔ gap (hr.2 a)

end Squeezing.Ward
