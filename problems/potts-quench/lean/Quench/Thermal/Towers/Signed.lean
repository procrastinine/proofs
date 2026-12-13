module

public import Quench.Thermal.Towers.Moment

/-!
# The signed transition

The Fourier test in conjugate coordinates gives a matrix with one
sign change in every column. Its column sums vanish. Each positive
moment below the strip boundary is strictly negative and its size
is bounded below by a fixed multiple of the initial weight.
-/

@[expose] public section
noncomputable section

open Filter Set Topology Real

namespace Quench.Tower

namespace Offsets

variable (o : Offsets) {r : ℝ}

def coeff (r : ℝ) (i : ℕ) :=
  sin (π*r) / sin (π*(o.c+r)) * (R (1+r) (2*o.β) i * R o.B (o.c+r) i)

theorem reflected_sine (a : ℝ) (i : ℕ) :
    sin (π*(-(i:ℝ)-a)) = -((-1)^i * sin (π*a)) := by
  rw [show π*(-(i:ℝ)-a) = -(π*a + i*π) by ring,sin_neg,sin_add_nat_mul_pi]

private theorem gamma_reflection {a : ℝ} (ha : a ∈ Ioo 0 1) (i : ℕ) :
    Gamma (-(i:ℝ)-a) = π / (-((-1)^i * sin (π*a))) / G (1+a) i := by
  have hh := Gamma_mul_Gamma_one_sub (-(i:ℝ)-a)
  rw [reflected_sine,show 1-(-(i:ℝ)-a) = i+(1+a) by ring] at hh
  exact (eq_div_iff (G_pos (by linarith [ha.1]) i).ne').mpr hh

private theorem gamma_ratio (hr : 0 ≤ r) (hu : o.Strip r) (i : ℕ) :
    Gamma (-(i:ℝ)-o.δ) / Gamma (-(i:ℝ)-r) =
      sin (π*r) / sin (π*o.c) * R (1+r) (1+o.δ) i := by
  rcases hr.eq_or_lt with rfl|hp
  · simp [Gamma_neg_nat_eq_zero]
  have ha : r ∈ Ioo 0 1 := ⟨hp,hu.2.trans o.δ_mem.2⟩
  rw [gamma_reflection o.δ_mem,gamma_reflection ha,R,c,
    show π*(1-o.δ) = π-π*o.δ by ring,sin_pi_sub]
  have hπ := pi_pos
  field_simp

private theorem signed_eq (hr : 0 ≤ r) (hu : o.Strip r) (i : ℕ) :
    -o.amp (2*o.β) i * (π / sin (π*(o.c+r)) * Gamma (-(i:ℝ)-o.δ) /
      Gamma (-(i:ℝ)-o.δ+1-(o.c+r))) = -o.coeff r i * o.v r i := by
  rw [show -(i:ℝ)-o.δ+1-(o.c+r) = -(i:ℝ)-r by unfold c;ring,mul_div_assoc,
    o.gamma_ratio hr hu, amp,o.β_shift,coeff,v,k]
  have hπ := pi_pos
  have hc := sine_pos o.c_mem
  have h1 := G_pos (o.strip_iff.mp hu).1 i
  have h2 := G_pos (by linarith [o.δ_mem.1] : 0 < 1+o.δ) i
  unfold R
  field_simp

theorem E_hasSum (hr : 0 ≤ r) (hu : o.Strip r) (i : ℕ) :
    HasSum (fun j => o.E j i * o.v r j) (-o.coeff r i * o.v r i) := by
  rw [← o.signed_eq hr hu i]
  refine ((beta_hasSum (o.strip_iff.mp hu) (nonPole_neg o.δ_mem i)).mul_left
    (-o.amp (2*o.β) i)).congr_fun fun j => ?_
  rw [E,mul_assoc,o.betaTerm_v]

theorem E_sum (i : ℕ) : HasSum (fun j => o.E j i) 0 := by
  simpa [coeff,v_zero] using o.E_hasSum le_rfl o.strip_zero i

theorem coeff_power (hr : 0 ≤ r) (hu : o.Strip r) :
    Power (fun i => R (1+r) (2*o.β) i * R o.B (o.c+r) i) 0 := by
  have h := (R_power (by positivity : 0 < 1+r)
    (by linarith [o.β_pos] : 0 < 2*o.β)).mul (R_power o.B_mem.1 (o.strip_iff.mp hu).1)
  rw [show (1+r)-2*o.β+(o.B-(o.c+r)) = 0 by unfold B c δ;ring] at h
  exact h

theorem coeff_pos (hr : 0 < r) (hu : o.Strip r) (i : ℕ) : 0 < o.coeff r i :=
  mul_pos (div_pos (sine_pos ⟨hr,hu.2.trans o.δ_mem.2⟩) (sine_pos (o.strip_iff.mp hu)))
    ((o.coeff_power hr.le hu).pos i)

theorem coeff_lower (hr : 0 < r) (hu : o.Strip r) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ i, κ ≤ o.coeff r i := by
  obtain ⟨C,hC,h⟩ := (o.coeff_power hr.le hu).lower
  have he := div_pos (sine_pos ⟨hr,hu.2.trans o.δ_mem.2⟩) (sine_pos (o.strip_iff.mp hu))
  refine ⟨_,mul_pos he (one_div_pos.mpr hC),fun i => mul_le_mul_of_nonneg_left ?_ he.le⟩
  rw [div_le_iff₀ hC,mul_comm]
  simpa using h i

theorem coeff_upper (hr : 0 ≤ r) (hu : o.Strip r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i, |o.coeff r i| ≤ C := by
  obtain ⟨C,hC,h⟩ := (o.coeff_power hr hu).upper
  refine ⟨|sin (π*r) / sin (π*(o.c+r))| * C,by positivity,fun i => ?_⟩
  rw [coeff,abs_mul,abs_of_pos ((o.coeff_power hr hu).pos i)]
  exact mul_le_mul_of_nonneg_left (by simpa using h i) (abs_nonneg _)

end Offsets

end Quench.Tower
end
