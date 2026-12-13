module

public import Squeezing.BinomialError
public import Squeezing.QuarticThermalEnergy

@[expose] public section

/-!
# Charge profiles with a controlled departure from the quadratic law

It is the cost of a single spin flip that determines spin readout. An
even charge energy can have extensive nonquadratic terms while the error
in this cost is only cubic in the charge density. The bounds here use
only this one-step condition, including for size-dependent energies.
-/

noncomputable section
namespace Squeezing
open ChainOperators Exchange SpinBath ChargeWave

/-- b/N is the quadratic coefficient and D bounds the error in one step. -/
structure RegularProfile (N : ℕ) (F : ℝ → ℝ) (b D : ℝ) : Prop where
  nonneg : 0 ≤ b
  bound : 0 ≤ D
  even : ∀ m, F (-m) = F m
  step : ∀ m : ℝ, |m| ≤ N/2 →
    |F (m+1)-F m - b*(2*m+1)/N| ≤ D*(1+|m|^3)/(N:ℝ)^3

namespace RegularProfile
variable {N : ℕ} {F : ℝ → ℝ} {b D t R g : ℝ}

theorem quartic (N : ℕ) {b : ℝ} (hb : 0 ≤ b) :
    RegularProfile N (QuarticThermal.potential N b) b 15 := by
  refine ⟨hb,by norm_num,fun m => by unfold QuarticThermal.potential; ring,?_⟩
  intro m _
  have he : QuarticThermal.potential N b (m+1) - QuarticThermal.potential N b m -
      b*(2*m+1)/N = (4*m^3+6*m^2+4*m+1)/(N:ℝ)^3 := by
    unfold QuarticThermal.potential
    ring
  rw [he,abs_div,abs_of_nonneg (by positivity : 0 ≤ (N:ℝ)^3)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hc (x : ℝ) (hx : 0 ≤ x) :
      x ≤ 1+x^3 ∧ x^2 ≤ 1+x^3 := by
    rcases le_total x 1 with h|h
    · constructor <;> nlinarith [pow_nonneg hx 3]
    · constructor <;> nlinarith [mul_nonneg (sq_nonneg x) (sub_nonneg.mpr h)]
  have hm := hc |m| (abs_nonneg _)
  calc
    _ ≤ 4*|m|^3+6*|m|^2+4*|m|+1 := by
      have h := abs_add_le (4*m^3+6*m^2+4*m) 1
      have h' := abs_add_le (4*m^3+6*m^2) (4*m)
      have h'' := abs_add_le (4*m^3) (6*m^2)
      norm_num only [abs_mul,abs_pow,abs_one,Nat.abs_ofNat] at h h' h''
      linarith only [h,h',h'']
    _ ≤ _ := by linarith [pow_nonneg (abs_nonneg m) 3]

theorem symmetry (h : RegularProfile N F b D) (t m : ℝ) :
    wave F t (-m) = wave F t m := by rw [wave,wave,h.even]

theorem wave_norm (F : ℝ → ℝ) (t m : ℝ) : ‖wave F t m‖=1 := norm_phase _

/-- R bounds the accumulated dimensionless nonquadratic scale D t / N. -/
theorem one_step (h : RegularProfile N F b D) (hN : 0 < N)
    (ht : 0 ≤ t) (hR : 0 ≤ R) (hT : D*t ≤ R*N) (hg : b*t=g)
    {m : ℝ} (hm : |m| ≤ N/2) :
    ‖wave F t (m+1) - (wave F t m * phase (-(g/N)) * phase (-(2*(g/N)*m)))‖ ≤
      R * envelope N m / N := by
  have hn : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hp : 0 < (N:ℝ) := by linarith
  unfold wave
  rw [←phase_add,←phase_add]
  apply (phase_lipschitz _ _).trans
  rw [show -t*F (m+1) - (-t*F m + -(g/N) + -(2*(g/N)*m)) =
    -t*(F (m+1)-F m-b*(2*m+1)/N) by rw [←hg]; ring,abs_mul,abs_neg,abs_of_nonneg ht]
  calc
    _ ≤ t*(D*(1+|m|^3)/(N:ℝ)^3) := mul_le_mul_of_nonneg_left (h.step _ hm) ht
    _ = D*t*((1+|m|^3)/(N:ℝ)^3) := by ring
    _ ≤ R*N*((1+|m|^3)/(N:ℝ)^3) := mul_le_mul_of_nonneg_right hT (by positivity)
    _ = R*((1+|m|^3)/N)/N := by field_simp
    _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (cubic_le hn _) hR) hp.le

theorem other_step (h : RegularProfile N F b D) (hN : 0<N)
    (ht : 0≤t) (hR : 0≤R) (hT : D*t ≤ R*N) (hg : b*t=g)
    {m : ℝ} (hm : |m| ≤ N/2) :
    ‖wave F t (m-1) - (wave F t m * phase (-(g/N)) * phase (2*(g/N)*m))‖ ≤
      R * envelope N m / N := by
  have hh := h.one_step hN ht hR hT hg (m:=-m) (by rwa [abs_neg])
  rw [show -m+1= -(m-1) by ring,h.symmetry,h.symmetry,mul_neg,neg_neg,envelope,abs_neg] at hh
  exact hh

theorem sector_norm {u : ℝ → ℂ} (hN : 0 < N)
    (h : ∀ m : ℝ, |m| ≤ N/2 → ‖u m‖ ≤ D * envelope N m) :
    ‖state N u‖^2 ≤ 6*D^2*N := by
  apply norm_from_coordinates hN
  intro x
  rw [apply_state,norm_mul]
  exact mul_le_mul_of_nonneg_right (h _ (QuarticThermal.charge_bounded x)) (norm_nonneg _)

end RegularProfile
end Squeezing
