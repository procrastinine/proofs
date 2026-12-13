module

public import Squeezing.WardCommutator

@[expose] public section

/-!
# A variational expression for susceptibility

The linear response to Q can be tested with any tangent vector z at a
ground state ψ. For an isolated ground state the supremum of the response
over these vectors gives the sharp quadratic bound on the energy.
The proof uses only the gap on the orthogonal complement of ψ.
-/

noncomputable section
namespace Squeezing.Ward
open GuardHilbert TowerIdentity Filter
open scoped InnerProductSpace Topology ComplexConjugate

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- The excitation gap measured relative to one normalized ground state. -/
def Gap (H : V →L[ℂ] V) (E : ℝ) (ψ : V) (Δ : ℝ) : Prop :=
  ∀ w, inner ℂ ψ w = 0 → Δ*‖w‖^2 ≤ expval (above H E) w

/-- Second-order energy gain on the path ψ + u z. -/
def response (H Q : V →L[ℂ] V) (E : ℝ) (ψ z : V) : ℝ :=
  2*(inner ℂ z (Q ψ)).re - expval (above H E) z

theorem abs_form_bound (B : V →L[ℂ] V) (v : V) :
    |expval B v| ≤ ‖B‖ * ‖v‖^2 := by
  refine abs_le.mpr ⟨?_, form_bound B v⟩
  have h := form_bound (-B) v
  change (inner ℂ v (-B v)).re ≤ ‖-B‖ * ‖v‖^2 at h
  rw [inner_neg_right, Complex.neg_re, norm_neg] at h
  exact neg_le.mp h

theorem complex_scaled_form (B : V →L[ℂ] V) (α : ℂ) (v : V) :
    expval B (α • v) = ‖α‖^2 * expval B v := by
  rw [expval, map_smul, inner_smul_left, inner_smul_right, ← mul_assoc,
    mul_comm (conj α) α, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.re_ofReal_mul]
  rfl

theorem sum_form {Q : V →L[ℂ] V} (hq : Q.toLinearMap.IsSymmetric) (v w : V) :
    expval Q (v + w) = expval Q v + 2*(inner ℂ w (Q v)).re + expval Q w := by
  simpa [trial] using! trial_form hq v w 1

variable {H Q : V →L[ℂ] V} {ψ : V} {E S Δ : ℝ}

theorem Ground.above_zero (g : Ground H E ψ) (α : ℂ) :
    above H E (α • ψ) = 0 := by
  rw [map_smul]
  change α • (H ψ - (E : ℂ) • ψ) = 0
  rw [g.eigen, sub_self, smul_zero]

theorem Ground.split (g : Ground H E ψ) (v : V) :
    ∃ (α : ℂ) (w : V), v = α • ψ + w ∧ inner ℂ ψ w = 0 ∧
      ‖v‖^2 = ‖α‖^2 + ‖w‖^2 ∧ expval (above H E) v = expval (above H E) w := by
  let α := inner ℂ ψ v
  let w := v - α • ψ
  have hv : v = α • ψ + w := (add_sub_cancel _ _).symm
  have hw : inner ℂ ψ w = 0 := by
    simp [w, α, inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, g.unit]
  refine ⟨α, w, hv, hw, ?_, ?_⟩
  · rw [hv, norm_add_sq (𝕜 := ℂ), norm_smul, g.unit, inner_smul_left, hw]
    simp
  · rw [hv, sum_form (above_symmetric g.symmetric E), g.above_zero]
    simp [expval, g.above_zero]

theorem response_orthogonal (g : Ground H E ψ) (h0 : inner ℂ ψ (Q ψ) = 0) (v : V) :
    ∃ w, inner ℂ ψ w = 0 ∧ response H Q E ψ v = response H Q E ψ w := by
  obtain ⟨α, w, hv, hw, _, he⟩ := g.split v
  refine ⟨w, hw, ?_⟩
  unfold response
  rw [he, hv, inner_add_left, inner_smul_left, h0, mul_zero, zero_add]

theorem response_overlap (hr : ∀ z, response H Q E ψ z ≤ S) (z : V) :
    (inner ℂ z (Q ψ)).re^2 ≤ S * expval (above H E) z := by
  have hd : discrim (expval (above H E) z) (-2 * (inner ℂ z (Q ψ)).re) S ≤ 0 := by
    apply discrim_le_zero
    intro t
    have h := hr ((t : ℂ) • z)
    rw [response, scaled_form, inner_smul_left, Complex.conj_ofReal, Complex.re_ofReal_mul] at h
    linarith
  unfold discrim at hd
  linarith

private theorem mixed_bound {A B R u : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hR : R^2 ≤ A*B) :
    2*u*R ≤ A + u^2*B := by
  apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity)
  nlinarith only [sq_nonneg (A-u^2*B), mul_le_mul_of_nonneg_left hR (sq_nonneg u)]

/-- A uniform bound on all tangent vectors gives a local lower bound
on the energy, with no smoothness assumption on perturbed eigenvectors. -/
theorem susceptibility_of_response (g : Ground H E ψ) (hQ : Q.toLinearMap.IsSymmetric)
    (h0 : inner ℂ ψ (Q ψ) = 0) (hΔ : 0 < Δ) (gap : Gap H E ψ Δ)
    (hr : ∀ z, response H Q E ψ z ≤ S) :
    SusceptibilityBound H Q E (2*S) := by
  have hS : 0 ≤ S := by simpa [response, expval] using! hr 0
  intro C hc
  have hC : 0 < C := by linarith
  let t := (1+2*S/C)/2
  have ht : 0 < t := by unfold t; positivity
  have ht1 : t < 1 := by
    have h := (div_lt_iff₀ hC).mpr (show 2*S < 1*C by linarith)
    unfold t
    linarith
  have htC : S ≤ t*(C/2) := by
    unfold t
    field_simp
    linarith
  have hf : ContinuousAt (fun u : ℝ => |u| * ‖Q‖) 0 := by fun_prop
  have hu : ∀ᶠ u : ℝ in 𝓝 0, |u| * ‖Q‖ < (1-t)*Δ :=
    hf.eventually_lt continuousAt_const (by simpa using! mul_pos (sub_pos.mpr ht1) hΔ)
  filter_upwards [hu] with u hu'
  intro v
  obtain ⟨α, w, hv, hw, hn, he⟩ := g.split v
  have hq : expval Q v = 2*(inner ℂ w (Q (α • ψ))).re + expval Q w := by
    rw [hv, sum_form hQ, complex_scaled_form Q α]
    simp [expval, h0]
  let e := expval (above H E) w
  have hgap : Δ*‖w‖^2 ≤ e := gap _ hw
  have he0 : 0 ≤ e := le_trans (by positivity) hgap
  have hsmall : u * expval Q w ≤ (1-t)*e := calc
    _ ≤ |u * expval Q w| := le_abs_self _
    _ = |u| * |expval Q w| := abs_mul _ _
    _ ≤ |u| * (‖Q‖ * ‖w‖^2) := mul_le_mul_of_nonneg_left (abs_form_bound Q w) (abs_nonneg _)
    _ = |u| * ‖Q‖ * ‖w‖^2 := (mul_assoc _ _ _).symm
    _ ≤ (1-t)*Δ*‖w‖^2 := mul_le_mul_of_nonneg_right hu'.le (sq_nonneg _)
    _ ≤ (1-t)*e := by rw [mul_assoc]; gcongr
  have hover := response_overlap hr (conj α • w)
  rw [inner_smul_left, starRingEnd_apply, starRingEnd_apply, star_star, complex_scaled_form, norm_star] at hover
  have hh : (inner ℂ w (Q (α • ψ))).re^2 ≤ t*e*(C/2*‖v‖^2) := by
    rw [map_smul, inner_smul_right]
    refine hover.trans ?_
    calc
      _ = S*‖α‖^2*e := (mul_assoc _ _ _).symm
      _ ≤ t*(C/2)*‖v‖^2*e := by
        have hn' : ‖α‖^2 ≤ ‖v‖^2 := by linarith [sq_nonneg ‖w‖]
        gcongr
      _ = _ := by ring
  have hm := mixed_bound (u := u) (by positivity) (by positivity) hh
  rw [field_form, hq]
  rw [above_form] at he
  change expval H v - E * ‖v‖^2 = e at he
  linarith only [hm, hsmall, he]

theorem susceptibility_iff_response (g : Ground H E ψ) (hQ : Q.toLinearMap.IsSymmetric)
    (h0 : inner ℂ ψ (Q ψ) = 0) (hΔ : 0 < Δ) (gap : Gap H E ψ Δ) :
    SusceptibilityBound H Q E (2*S) ↔ ∀ z, response H Q E ψ z ≤ S := by
  refine ⟨fun h z => ?_, susceptibility_of_response g hQ h0 hΔ gap⟩
  rw [response, above_form]
  linarith [h.test g hQ z]

end Squeezing.Ward
