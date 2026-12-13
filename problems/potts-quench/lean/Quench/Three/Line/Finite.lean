module

public import Quench.Three.Line.RowMass

/-!
# Removing the exterior at growing spatial aspect ratios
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

namespace Period

variable [NeZero M] {S : RowSpectrum Colour M} {L : ℕ} {U β : ℝ}

def squareSample (S : RowSpectrum Colour M) (f : Colour → ℝ) (k : ℤ) (L : ℕ) (p : ℝ) :=
  (∑' j : ℤ, cos (p*j)*observed S f k L j) / (M:ℝ)

theorem relative (h : IsolatedVacuum S) (hu : S.squareSize ell M ≤ U)
    (ho : S.Orthonormal) (hf : ∑ i, f i = 0)
    (hz : ∀ i ∈ Modular.window S origin, ∀ b ∈ Modular.window S origin, S.spin f i b = 0)
    (hg : 1 ≤ growth Colour normalization M) (k : ℤ) (hl : 2*M ≤ L) (p : ℝ) :
    |squareSample S f k L p - vacuumSample S f k p| ≤
      20*(1+U)*aspect M L*meanSpin normalization f M := by
  obtain ⟨hs,ht⟩ := series_mass hf M
  have hM := NeZero.pos M
  have hU := (zero_le_one.trans (S.squareSize_ge calibrated M)).trans hu
  have hA : 0 < aspect M L := exp_pos _
  rw [squareSample,vacuumSample,← sub_div,abs_div,abs_of_pos (show (0:ℝ) < M by positivity),
    div_le_iff₀ (by positivity)]
  refine (Window.dominated (observed_sum S f k L p) (hs.mul_left ((1+U)*aspect M L))
    (b := fun j : ℤ => cos (p*j)*vacuumMode S f k j.natAbs) ?_).trans ?_
  · intro j
    refine (Window.cos_le _ _ _).trans ((at_site h hu ho hf hz hg k hl j).trans ?_)
    rw [mul_assoc,mul_assoc]
    exact mul_le_mul_of_nonneg_left (Period.split hf L j) (by positivity)
  rw [tsum_mul_left]
  linarith [mul_le_mul_of_nonneg_left ht (show 0 ≤ (1+U)*aspect M L by positivity)]

theorem discrete (k : ℤ) :
    ∀ᶠ M : ℕ in atTop, ∀ [NeZero M] (S : RowSpectrum Colour M), S.Orthonormal →
      ∀ L : ℕ, M ≤ L → (L:ℝ) ≤ 65*M*log M → ∀ β : ℝ, 0 ≤ β →
      |velocity ell*β-M| ≤ 1 → ∀ (e : ℝ) (f : Colour → ℝ), FK.spinVariance f = 1 →
      ∀ i : ℤ, |Spatial.cutMode e β f k L i - observed S f k L i| ≤ Window.cost M i.natAbs := by
  filter_upwards [timeMode_bound 65 k,eventually_gt_atTop 0] with M h hM
  intro _ S ho L hl hL β hβ ht e f hv i
  let : NeZero L := ⟨(hM.trans_le hl).ne'⟩
  unfold Spatial.cutMode observed
  split_ifs with hi
  · have hh := Spatial.included_abs hi
    let j : Fin L := ⟨i.natAbs,by omega⟩
    have he := h L hl hL β hβ ht e f hv j
    rw [ho.timeMode_expansion calibrated f k j] at he
    have hw := Window.central_wide (j := i.natAbs) hM
      ((show 2*(i.natAbs:ℝ) ≤ L by exact_mod_cast hh).trans hL)
    exact (Complex.abs_re_le_norm _).trans (he.trans hw)
  rw [sub_self,abs_zero]
  unfold Window.cost
  positivity

theorem discrete_sum (k : ℤ) :
    ∀ᶠ M : ℕ in atTop, ∀ [NeZero M] (S : RowSpectrum Colour M), S.Orthonormal →
      ∀ L : ℕ, M ≤ L → (L:ℝ) ≤ 65*M*log M → ∀ β : ℝ, 0 ≤ β →
      |velocity ell*β-M| ≤ 1 → ∀ (e : ℝ) (f : Colour → ℝ), FK.spinVariance f = 1 →
      ∀ p : ℝ, |(∑' j : ℤ, cos (p*j)*Spatial.cutMode e β f k L j)/M -
        squareSample S f k L p| ≤ 16386*(M:ℝ)^(-(79/80:ℝ)) := by
  filter_upwards [discrete k,eventually_gt_atTop 0] with M h hM
  intro _ S ho L hl hL β hβ ht e f hv p
  rw [← mul_one (16386:ℝ),squareSample]
  exact Window.compare hM zero_le_one (Spatial.cut_sum e β f p k L) fun i =>
    (Window.cos_le _ _ _).trans ((h S ho L hl hL β hβ ht e f hv i).trans_eq (one_mul _).symm)

end Period

end Quench.Potts.Three.Magnetic
end
