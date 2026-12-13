module

public import Quench.Three.Gap
public import Quench.Three.Characters.Thermal

/-!
# The limiting partition function at every aspect and on both parities
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Potts.Three

open Real Matrix Spectral Spatial

variable {a b t L : ℝ} {ι : Type*} {N : ι → ℕ} {f : Filter ι}

/-- The bulk-subtracted partition function on a torus with aspect ratio a.
Its definition records the eventual counts in joint energy and momentum windows. -/
def torusLimit (a : ℝ) := Modular.transform Modular.count a 0

theorem torus_all (ha : 0 < a) :
    Tendsto (fun n : ℕ => torusValue Colour ell n a) atTop (𝓝 (torusLimit a)) := by
  let S := fun n => Classical.choice (row_spectrum Colour n)
  have h := Modular.thermal_limit (N := id) S tendsto_id ha (w := 0) (by norm_num)
  exact h.congr fun n => by
    rw [calibrated.torus_sum (S n)]
    simp only [id_eq,RowSpectrum.oblique,RowLine.tiltedRate,mul_zero,cosh_zero,sinh_zero,
      zero_mul,one_mul,add_zero]

theorem torusLimit_ge (ha : 0 < a) : 1 ≤ torusLimit a := by
  exact ge_of_tendsto (torus_all ha)
    ((eventually_gt_atTop 0).mono fun _ h => calibrated.torus_ge h ha.le)

theorem torusLimit_pos (ha : 0 < a) : 0 < torusLimit a :=
  zero_lt_one.trans_le (torusLimit_ge ha)

theorem torus_inversion (ha : 0 < a) : torusLimit a = torusLimit (1/a) := by
  obtain ⟨d,hd,h⟩ := Modular.thermal_inversion
  simpa only [torusLimit,neg_zero] using h a 0 ha (by simpa using hd)

def scaledHeat (a : ℝ) := exp (-(2*π/15)*a) * torusLimit a

theorem heat_all (ha : 0 < a) :
    Tendsto (fun n : ℕ => heatSize Colour ell n (a*n)) atTop (𝓝 (scaledHeat a)) := by
  have hv := (vacuum_limit.mul_const (-a)).rexp
  have h := hv.mul (torus_all ha)
  rw [show 2*π/15 * -a = -(2*π/15)*a by ring] at h
  refine h.congr fun n => ?_
  rw [torusValue,calibrated.partition,← mul_assoc,← exp_add,
    show -(n:ℝ) * (ringVacuum Colour n).line.rate normalization * -a +
      a*n * -(ringVacuum Colour n).line.rate normalization = 0 by ring,
    exp_zero,one_mul]

theorem scaledHeat_ge (ha : 0 < a) : 1 ≤ scaledHeat a :=
  ge_of_tendsto (heat_all ha) (.of_forall fun n =>
    heatSize_ge Colour ell_pos.le ell_upper n (a*n))

end Quench.Potts.Three
end
