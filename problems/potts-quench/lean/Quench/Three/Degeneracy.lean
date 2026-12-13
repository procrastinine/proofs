module

public import Quench.Three.Gap
public import Quench.Potts.Rectangles.RemainingLevels
public import Quench.Potts.EnergyDimension

/-!
# Multiplicity of the first eigenvalue above the vacuum on either parity
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Potts.Three

open Real Matrix Spectral

variable {n : ℕ}

theorem only_two {d : ℝ} (hd : d < 4.6) :
    ∀ᶠ n : ℕ in atTop, ∀ S : RowSpectrum Colour n,
      ∃ i j, i ≠ j ∧ (S.line i).energy = ringFirst Colour n ∧
        (S.line j).energy = ringFirst Colour n ∧
        ∀ k, k ≠ i → k ≠ j → (ringVacuum Colour n).energy < (S.line k).energy →
          d < S.scaled normalization k := by
  have h := isolated.remaining calibrated bounded_heat doublet (by decide) hd
  filter_upwards [h,eventually_gt_atTop 0] with n hn hn'
  intro S
  obtain ⟨i,j,hij,hi,hj⟩ := S.twice_first (by decide) hn'
  refine ⟨i,j,hij,hi,hj,fun k hki hkj hk => hn S i j hij hi hj k hki hkj ?_⟩
  exact div_pos (sub_pos.mpr hk) (velocity_pos ell_pos.le ell_upper)

/-- This is the dimension over ℂ of the eigenspace of the full matrix. -/
theorem multiplicity :
    ∀ᶠ n : ℕ in atTop, Module.finrank ℂ (energySpace Colour n (ringFirst Colour n)) = 2 := by
  filter_upwards [only_two (show (1:ℝ) < 4.6 by norm_num),
    first_below (show 2*π/15 < 1 by linarith [pi_lt_four]),
    eventually_gt_atTop 0] with n hn hl hn'
  obtain ⟨S⟩ := row_spectrum Colour n
  obtain ⟨i,j,hij,hi,hj,h⟩ := hn S
  have hh := (S.first_index (by decide) hn').1
  have he : ({k | (S.line k).energy = ringFirst Colour n} : Finset _) = ({i,j} : Finset _) := by
    ext k
    simp only [mem_filter,mem_univ,true_and,mem_insert,mem_singleton]
    constructor
    · intro hk
      by_contra! hv
      exact (hl (S.line k) hk).not_ge (h k hv.1 hv.2 (hh.trans_eq hk.symm)).le
    rintro (rfl|rfl)
    · exact hi
    exact hj
  rw [S.energy_dimension,he,card_pair hij]

/-- The part of the spectrum above the doublet is separated from it
by a further macroscopic interval in the scaled energy. -/
theorem above_first {d : ℝ} (hd : d < 4.6 + 2*π/15) :
    ∀ᶠ n : ℕ in atTop, ∀ e : ℝ, ringFirst Colour n < e →
      ∀ y : (Fin n → Colour) → ℂ, y ≠ 0 → y ∈ energySpace Colour n e →
        d < n * ((e - (ringVacuum Colour n).energy)/velocity ell) := by
  obtain ⟨a,ha,hb⟩ := exists_between (show d-2*π/15 < 4.6 by linarith)
  filter_upwards [only_two hb,vacuum_limit.eventually (lt_mem_nhds
    (show d-a < 2*π/15 by linarith)),eventually_gt_atTop 0] with n hn hv hn'
  intro e he y hy h
  obtain ⟨S⟩ := row_spectrum Colour n
  obtain ⟨i,j,_,hi,hj,hh⟩ := hn S
  obtain ⟨k,hk⟩ := S.energy_index hy (mem_energySpace.mp h)
  have hi' : k ≠ i := by rintro rfl;exact he.ne (hi.symm.trans hk)
  have hj' : k ≠ j := by rintro rfl;exact he.ne (hj.symm.trans hk)
  have hr := hh k hi' hj' (((S.first_index (by decide) hn').1.trans he).trans_eq hk.symm)
  rw [← hk,← RowLine.gap,(S.line k).gap_eq _ normalization]
  unfold RowSpectrum.scaled at hr
  linarith

end Quench.Potts.Three
end
