module

public import Squeezing.ProfileClock
public import Squeezing.QuarticThermalWindow

@[expose] public section

/-!
# Planar order, charge fluctuations and polarized spin squeezing

One hypothesis on the Hamiltonian controls both the static and the
dynamic questions. Each outward flip costs at least the quadratic
increment. Its excess is between zero and a bounded multiple of the
corresponding quartic increment. The multiple can differ at each step.
-/

noncomputable section
namespace Squeezing
open ChainOperators Conjecture Axial QuarticThermal Filter HybridGibbs
open scoped Topology

/-- The multiple r may depend on the starting charge m. -/
structure AxialBand (N : ℕ) (F : ℝ → ℝ) (b M : ℝ) : Prop where
  nonneg : 0 ≤ b
  bound : 1 ≤ M
  even : ∀ m, F (-m) = F m
  increment : ∀ m : ℝ, ∃ r ∈ Set.Icc (0:ℝ) M,
    F (m+1)-F m = b*(2*m+1)/N + r*((m+1)^4-m^4)/(N:ℝ)^3

namespace AxialBand
variable {N : ℕ} {F : ℝ → ℝ} {b M : ℝ}

theorem quartic (N : ℕ) {b : ℝ} (hb : 0 ≤ b) :
    AxialBand N (potential N b) b 1 := by
  refine ⟨hb,le_rfl,fun m => by unfold potential; ring,fun m => ⟨1,⟨zero_le_one,le_rfl⟩,?_⟩⟩
  unfold potential
  ring

theorem regular (h : AxialBand N F b M) : RegularProfile N F b (15*M) := by
  have hp := zero_le_one.trans h.bound
  refine ⟨h.nonneg,by positivity,h.even,?_⟩
  intro m hm
  obtain ⟨r,hr,he⟩ := h.increment m
  have hq := (RegularProfile.quartic N h.nonneg).step m hm
  rw [show F (m+1)-F m - b*(2*m+1)/N =
    r*(potential N b (m+1)-potential N b m - b*(2*m+1)/N) by
      rw [he]; unfold potential; ring,abs_mul,abs_of_nonneg hr.1]
  apply (mul_le_mul hr.2 hq (abs_nonneg _) hp).trans
  exact le_of_eq (by ring)

theorem confining (h : AxialBand N F b M) : Confining F (b/N) := by
  intro m
  obtain ⟨r,hr,he⟩ := h.increment m
  have hh := Confining.quartic (show 0 ≤ r/(N:ℝ)^3 from div_nonneg hr.1 (by positivity)) m
  rw [he]
  simp only [div_eq_mul_inv] at hh ⊢
  linear_combination hh

private theorem step_nonneg {x : ℝ} (hx : 0 ≤ x) (z : ℝ) :
    0 ≤ (2*z+1)*probe x (z+1/2) ∧
    0 ≤ ((z+1)^4-z^4)*probe x (z+1/2) := by
  unfold probe
  rw [show 2*z+1 = 2*(z+1/2) by ring,
    show (z+1)^4-z^4 = (4*(z+1/2)^2+1)*(z+1/2) by ring]
  constructor
  · rw [←mul_div_assoc]
    apply div_nonneg _ (by positivity)
    nlinarith only [mul_nonneg hx (sq_nonneg (z+1/2))]
  · rw [←mul_div_assoc]
    apply div_nonneg _ (by positivity)
    have hh : 0 ≤ (4*(z+1/2)^2+1)*x*(z+1/2)^2 := by positivity
    linarith only [hh]

theorem growth (h : AxialBand N F b M) (hN : 0 < N) :
    Growth F ((N:ℝ)*Real.sqrt N) (M*(2*b/N+4/((N:ℝ)*Real.sqrt N))) := by
  intro m
  let x := (N:ℝ)*Real.sqrt N
  have ha := step_nonneg (show 0 ≤ x by unfold x; positivity) m
  obtain ⟨r,hr,he⟩ := h.increment m
  rw [he,mul_assoc M]
  apply le_trans _ (mul_le_mul_of_nonneg_left (potential_growth hN h.nonneg m)
    (zero_le_one.trans h.bound))
  have h₁ := mul_le_mul_of_nonneg_right h.bound
    (mul_nonneg (div_nonneg h.nonneg (Nat.cast_nonneg N)) ha.1)
  have h₂ := mul_le_mul_of_nonneg_right hr.2
    (div_nonneg ha.2 (show 0 ≤ (N:ℝ)^3 by positivity))
  unfold x at h₁ h₂
  unfold potential
  simp only [div_eq_mul_inv] at h₁ h₂ ⊢
  linear_combination h₁ + h₂

end AxialBand
end Squeezing
