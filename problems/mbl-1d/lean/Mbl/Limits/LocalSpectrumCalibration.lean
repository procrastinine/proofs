module

public import Mbl.Limits.LocalSpectrumLoss

/-!
# A common scale for all volumes

One prefactor suffices for every overlap floor f and spatial cost M.
The power of the overlap is explicit, so probabilistic estimates on f
can be used without repeating the choice of scales.
-/

@[expose] public section

noncomputable section

namespace Mbl.Limits

open Filter
open scoped Topology

namespace Slow

/-- Error of an observable obtained by cutting at scale n. -/
def error (g C : ℝ) (n : ℕ) := C * (n : ℝ)^2 * Real.exp (-g*n)

/-- Growth of the squared norm before including the spatial prefactor. -/
def size (g η : ℝ) (n : ℕ) :=
  (n : ℝ) * Real.log (2*n) * Real.exp ((η*g)*n)

/-- A choice of scale independent of the particular Hilbert space,
measured vector and dynamics. -/
structure Calibration (g η C : ℝ) (N : ℕ) (c : ℝ) : Prop where
  pos : 0 < c
  choose : ∀ {T f M : ℝ}, 1 ≤ T → 0 < f → f ≤ 1 → 0 < M →
    ∃ (n : ℕ) (R : ℝ), N ≤ n ∧ 0 < R ∧ M * size g η n ≤ R ∧
      error g C n * T ≤ f / 8 ∧
      (c * f^(3+η) / M) / loss η T ≤ (f/2)^2 / (4*R)

variable {g η C : ℝ}

/-- The shift depends only on the deterministic parameters g, η, C
and the starting scale. The overlap and the spatial cost may be random. -/
theorem calibrate (hg : 0 < g) (hη : 0 ≤ η) (hC : 0 < C) (N : ℕ) :
    ∃ c : ℝ, Calibration g η C N c := by
  obtain ⟨K,hK,hk⟩ := select hg hη (show 0 < 8*C by positivity) N
  obtain ⟨L,hL,hl⟩ := rescale hη zero_lt_one
  refine ⟨1 / (16 * K * L),by positivity,?_⟩
  intro T f M hT hf hf1 hM
  have hi := (one_le_inv₀ hf).mpr hf1
  obtain ⟨n,hn,he,hs⟩ := hk (f⁻¹ * T) (one_le_mul_of_one_le_of_one_le hi hT)
  have hh := hl f⁻¹ T hi hT
  rw [Real.inv_rpow hf.le] at hh
  have hp := loss_pos η hT
  let R := M * (K * (L * (f^(η+1))⁻¹ * loss η T))
  refine ⟨n,R,hn,by unfold R; positivity,?_,?_,?_⟩
  · exact mul_le_mul_of_nonneg_left
      (hs.trans (mul_le_mul_of_nonneg_left hh hK.le)) hM.le
  · have hu : 8 * error g C n * T / f ≤ 1 := by
      unfold error
      convert he using 1
      ring
    rw [div_le_iff₀ hf] at hu
    linarith
  · have hpow : f^(3+η) = f^2 * f^(η+1) := by
      rw [show 3 + η = 2 + (η+1) by ring, Real.rpow_add hf, Real.rpow_two]
    unfold R
    rw [hpow]
    apply le_of_eq
    field_simp
    ring

end Slow

end Mbl.Limits
