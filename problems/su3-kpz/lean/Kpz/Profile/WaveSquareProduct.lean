module

public import Kpz.Profile.WaveSquarePower

/-!
# The four factors of the first variation

Three factors can be bounded by their operator norms. The fourth is
estimated in normalized Hilbert--Schmidt norm. Keeping its mean square
on the event of moderate singular values saves a full power of the
square side. A single deterministic inequality controls the other event
by four high moments, without an independence assumption.
-/

@[expose] public section

noncomputable section

open Real MeasureTheory

namespace Kpz.Profile.UniformColour.Certificate.Square.Variation

variable {L B R : ℝ} {p : ℕ}

def product (X : Fin 4 → ℝ) (R : ℝ) := (‖X 0‖ * ‖X 1‖ * ‖X 2‖)^2 * R

private lemma cutoff (X : Fin 4 → ℝ) (hp : 8 ≤ p) (hb : 0 < B)
    (hr : 0 ≤ R) (hR : R ≤ ‖X 3‖^2) :
    product X R ≤ B^6 * R + B^8 / B^p * ∑ i, ‖X i‖^p := by
  obtain ⟨j,hj,hm⟩ := Finset.univ.exists_max_image (fun i => ‖X i‖) Finset.univ_nonempty
  have ha (i : Fin 4) : ‖X i‖ ≤ ‖X j‖ := hm i (Finset.mem_univ i)
  have he : product X R ≤ ‖X j‖^6 * R := by
    unfold product
    apply mul_le_mul_of_nonneg_right _ hr
    rw [show ‖X j‖^6 = (‖X j‖ * ‖X j‖ * ‖X j‖)^2 by ring]
    gcongr
    all_goals exact ha _
  apply he.trans
  rcases le_total ‖X j‖ B with hl|hl
  · exact le_add_of_le_of_nonneg (by gcongr) (by positivity)
  · have h₁ : R ≤ ‖X j‖^2 := hR.trans (pow_le_pow_left₀ (norm_nonneg _) (ha _) 2)
    have h₂ := pow_le_pow_right₀ (one_le_div hb |>.mpr hl) hp
    rw [div_pow,div_pow,div_le_div_iff₀ (by positivity) (by positivity)] at h₂
    have h₃ : ‖X j‖^8 ≤ B^8 / B^p * ‖X j‖^p := by
      rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
      exact h₂.trans_eq (mul_comm _ _)
    apply le_add_of_nonneg_of_le (by positivity)
    calc
      _ ≤ ‖X j‖^6 * ‖X j‖^2 := by gcongr
      _ = ‖X j‖^8 := by ring
      _ ≤ _ := h₃.trans (mul_le_mul_of_nonneg_left
        (Finset.single_le_sum (f:=fun i => ‖X i‖^p) (fun _ _ => by positivity) hj)
        (by positivity))

private lemma negligible (hL : 10^27 ≤ L) :
    (2*cap L)^8 / (2*cap L)^⌊L⌋₊ * (4*(cap L)^⌊L⌋₊) ≤ 1 := by
  have hb := cap_pos (lt_of_lt_of_le (by norm_num) hL)
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity),one_mul,mul_pow _ _ ⌊L⌋₊]
  apply le_trans _ (mul_le_mul_of_nonneg_right (cap_tail hL) (by positivity))
  exact le_of_eq (by ring)

private lemma cost (hL : 10^27 ≤ L) :
    (2*cap L)^6 * (10^4*L*log L) + 1 ≤ 10^6*(cap L)^6 * L*log L := by
  have hl : 1 ≤ L := le_trans (by norm_num) hL
  have hg : 1 ≤ log L := by
    have hh := Real.log_le_log (by positivity) hL
    rw [Real.log_pow] at hh
    norm_num at hh
    linarith only [hh,log_ten_lower]
  have hb : 1 ≤ cap L := by
    unfold cap
    exact one_le_mul_of_one_le_of_one_le (by norm_num)
      (Real.one_le_rpow hl (by norm_num))
  have he : 1 ≤ cap L ^ 6 * L * log L :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hb) hl) hg
  linarith only [he]

variable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}

/-- The last factor is measured by the normalized squared length R of
its action on a uniform random direction. -/
theorem integrated {X : Fin 4 → Ω → ℝ} {R f : Ω → ℝ} (hL : 10^27 ≤ L) (hh : ∀ i, High ν L (X i))
    (hr : ∀ ω, 0 ≤ R ω) (hi : Integrable R ν)
    (hu : ∀ ω, R ω ≤ ‖X 3 ω‖^2) (hm : ∫ ω, R ω ∂ν ≤ 10^4*L*log L)
    (hf : ∀ ω, 0 ≤ f ω) (hf' : ∀ᵐ ω ∂ν, f ω ≤ product (fun i => X i ω) (R ω)) :
    (∫ ω, f ω ∂ν) ≤ 10^6*(cap L)^6 * L*log L := by
  let B := 2*cap L
  let p := ⌊L⌋₊
  have hb : 0 < B := mul_pos (by norm_num) (cap_pos (lt_of_lt_of_le (by norm_num) hL))
  have hx i := (hh i).power (by have := floor_ge_eight hL; omega)
  have hsum := integrable_finsetSum Finset.univ (fun i _ => (hx i).1)
  have h₁ := hi.const_mul (B^6)
  have h₂ := hsum.const_mul (B^8 / B^p)
  have h₃ : Integrable (fun ω => B^6 * R ω + B^8 / B^p * ∑ i, ‖X i ω‖^p) ν := h₁.add h₂
  refine le_trans (integral_mono_of_nonneg ?_ h₃ ?_) ?_
  · exact Filter.Eventually.of_forall hf
  · filter_upwards [hf'] with ω hω
    exact hω.trans (cutoff (fun i => X i ω) (floor_ge_eight hL) hb (hr ω) (hu ω))
  rw [integral_add h₁ h₂,integral_const_mul,integral_const_mul,
    integral_finsetSum _ (fun i _ => (hx i).1)]
  apply le_trans _ (cost hL)
  refine add_le_add (mul_le_mul_of_nonneg_left hm (by positivity)) ?_
  apply le_trans _ (negligible hL)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have he := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => (hx i).2)
  simpa using he

end Kpz.Profile.UniformColour.Certificate.Square.Variation

