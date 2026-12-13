module

public import Quench.Three.Characters.Stable

/-!
# Normalization of the limiting multiplicities

Only the vacuum label has a negative rate. The isolated first gap and
the simple microscopic ground state fix its coefficient to one.
-/

@[expose] public section
noncomputable section

open Finset Filter Topology
namespace Quench.Potts.Three.Modular

open Spectral Real

def origin : Label := ⟨0,0,0⟩

theorem origin_rate : origin.rate = -(2*π/15) := by
  norm_num [Label.rate,Label.height,origin,number]
  ring

theorem origin_momentum : origin.momentum = 0 := by simp [Label.momentum,Label.spin,origin]

theorem label_neg {a : Label} (h : a.rate < 0) : a = origin := by
  have h₁ : a.height < 0 := by
    by_contra! h₀
    exact h.not_ge (mul_nonneg (by positivity) (by exact_mod_cast h₀))
  obtain ⟨i,m,k⟩ := a
  fin_cases i <;> norm_num [Label.height,number,origin] at h₁ ⊢ <;> omega

theorem origin_window :
    ∀ᶠ n : ℕ in atTop, ∀ S : RowSpectrum Colour n, ∀ i,
      i ∈ window S origin ↔ ¬ 0 < (S.line i).gap (ringVacuum Colour n) ell := by
  have hv := vacuum_limit.eventually (lt_mem_nhds (show 1/4 < 2*π/15 by linarith [pi_gt_three]))
  filter_upwards [uniform_site 0 (by norm_num : (0:ℝ) < 1/20),
    first_window (1/20) (by norm_num),hv] with n hn hf hg
  intro S i
  rw [mem_window]
  constructor
  · intro h hp
    have hh := (abs_le.mp h.1).2
    rw [origin_rate,RowSpectrum.scaled] at hh
    rcases hf _ hp with hl|hl
    · linarith [(abs_le.mp hl).1,pi_gt_three]
    linarith [pi_gt_three]
  intro h
  have hs := S.scaled_ground normalization ell_pos.le ell_upper h
  unfold RowSpectrum.scaled at hs
  obtain ⟨a,ha,hp⟩ := hn (S.line i) (by linarith)
  have hh := label_neg (a := a) (by linarith [(abs_le.mp ha).1])
  rw [← hh]
  exact ⟨ha,hp⟩

theorem count_origin : count origin = 1 := by
  obtain ⟨n,hn,he⟩ := (origin_window.and (count_eventually origin)).exists
  obtain ⟨S⟩ := row_spectrum Colour n
  rw [← he S,multiplicity]
  have hh : (#(window S origin):ℝ) = 1 := by
    refine Eq.trans ?_ (S.ground_count (ringVacuum Colour _) ell_pos.le ell_upper)
    rw [← mul_one (#(window S origin):ℝ),← nsmul_eq_mul,← sum_const,
      show window S origin = univ.filter (fun i => i ∈ window S origin) by ext; simp,sum_filter]
    refine sum_congr rfl fun i _ => ?_
    simp only [hn S i,ite_not]
  exact_mod_cast hh

end Quench.Potts.Three.Modular
end
