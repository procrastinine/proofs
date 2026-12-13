module

public import Quench.Three.Line.Aspect
public import Quench.Three.Spin.SampleLimit
public import Quench.Three.Spin.Doublet

/-!
# Normalizing the absolute errors by the first spin doublet
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Potts.Three.Magnetic

open Modular
open scoped Real

variable {w : ℕ → Weights} {u C a r θ t : ℝ} {j : ℕ} {z : ℂ}

open SpinTorus RowSpectrum Real Spectral
open scoped Classical

variable {M m l : ℕ} {f : Colour → ℝ}
local notation "Ω₀" => (ringVacuum Colour M)
local notation "X" => (Fin M → Colour)

open Window
local notation "x₀" => (2/15:ℝ)

variable {ι : Type*} {b : Filter ι} {N L : ι → ℕ} [∀ i, NeZero (N i)]
  {S : ∀ i, RowSpectrum Colour (N i)} {β p : ι → ℝ} {κ : ℝ}

theorem mass_eq_doublet :
    ∀ᶠ n : ℕ in atTop, ∀ [NeZero n] (T : RowSpectrum Colour n) (f : Colour → ℝ),
      magneticMass T f = doubletWeight T f := by
  filter_upwards [vacuum_indices,doublet_indices] with m hm he
  intro _ T f
  rw [magneticMass,hm T,he T,doubletWeight]

theorem mass_pos (hf : ∑ i, f i = 0) (hv : FK.spinVariance f = 1)
    (hn : Tendsto N b atTop) (ho : ∀ i, (S i).Orthonormal) :
    ∀ᶠ i in b, 0 < magneticMass (S i) f := by
  obtain ⟨d,hd,h⟩ := magnetic_lower hf hv
  filter_upwards [hn.eventually h] with i hi
  exact (mul_pos hd (mean_pos hf hv (NeZero.pos _))).trans_le (hi _ (ho i))

theorem power_cost {B c d x y : ℝ} (hB : 0 ≤ B) (hc : 0 < c) (hd : 0 < d)
    (hM : 0 < M) (hx : c / (M:ℝ)^(59/60:ℝ) ≤ x) (hy : d*x ≤ y) :
    B * (M:ℝ)^(-(79/80:ℝ)) ≤ B / (d*c) * (M:ℝ)^(-(1/240:ℝ)) * y := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_left hx hd.le).trans hy) (by positivity))
  rw [show -(79/80:ℝ) = -(1/240:ℝ) - 59/60 by norm_num, Real.rpow_sub (by positivity)]
  exact le_of_eq (by field_simp)

theorem negligible (hf : ∑ i, f i = 0) (hv : FK.spinVariance f = 1)
    (hn : Tendsto N b atTop) (ho : ∀ i, (S i).Orthonormal)
    {e v : ι → ℝ} {B : ℝ} (hB : 0 ≤ B) (hu : Tendsto v b (𝓝 0))
    (he : ∀ᶠ i in b, |e i| ≤ B * (N i:ℝ)^(-(79/80:ℝ)) +
      v i * meanSpin normalization f (N i)) :
    Tendsto (fun i => e i / magneticMass (S i) f) b (𝓝 0) := by
  obtain ⟨c,hc,h⟩ := spin_lower hf hv (show (29/30:ℝ) < 59/60 by norm_num)
  obtain ⟨d,hd,h₁⟩ := magnetic_lower hf hv
  have h₂ := (((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/240)).comp
    (tendsto_natCast_atTop_atTop.comp hn)).const_mul (B/(d*c))).add (hu.abs.div_const d)
  rw [mul_zero,abs_zero,zero_div,add_zero] at h₂
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ h₂
  filter_upwards [he,hn.eventually h₁,mass_pos hf hv hn ho] with i hi h₃ hp
  rw [Real.dist_eq,sub_zero,abs_div,abs_of_pos hp,div_le_iff₀ hp,add_mul]
  have hh := h₃ (S i) (ho i)
  have hi' := power_cost hB hc hd (NeZero.pos (N i)) (h _ (NeZero.pos _)) hh
  refine hi.trans (add_le_add hi' ?_)
  refine (mul_le_mul_of_nonneg_right (le_abs_self (v i))
    (meanSpin_nonneg calibrated f _)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hh (div_nonneg (abs_nonneg (v i)) hd.le))
  rw [← mul_assoc,div_mul_cancel₀ _ hd.ne']

theorem negligible_power (hf : ∑ i, f i = 0) (hv : FK.spinVariance f = 1)
    (hn : Tendsto N b atTop) (ho : ∀ i, (S i).Orthonormal)
    {e : ι → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (he : ∀ᶠ i in b, |e i| ≤ B * (N i:ℝ)^(-(79/80:ℝ))) :
    Tendsto (fun i => e i / magneticMass (S i) f) b (𝓝 0) :=
  negligible hf hv hn ho hB (tendsto_const_nhds (x := 0)) (by simpa using he)

end Quench.Potts.Three.Magnetic
end
