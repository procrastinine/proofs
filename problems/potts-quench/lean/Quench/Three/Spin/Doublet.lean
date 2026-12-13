module

public import Quench.Three.Spin.AllLengths
public import Quench.Three.Degeneracy

/-!
# The two lowest distinct energy levels and the physical spin weight
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Potts.Three.Magnetic

open Modular
open scoped Real

variable {w : ℕ → Weights} {u C a r θ t : ℝ} {j : ℕ} {z : ℂ}

open Real SpinTorus FK Spectral
open scoped Classical

variable {f : Colour → ℝ} {n : ℕ} [NeZero n]
local notation "γ₀" => (26/25:ℝ)

theorem vacuum_indices :
    ∀ᶠ n : ℕ in atTop, ∀ S : RowSpectrum Colour n,
      Modular.window S origin = ({i | (S.line i).energy = (ringVacuum Colour n).energy} : Finset _) := by
  filter_upwards [origin_window] with m hm
  intro S
  ext i
  simp only [hm S i,mem_filter,mem_univ,true_and,RowLine.gap]
  rw [div_pos_iff_of_pos_right (velocity_pos ell_pos.le ell_upper), sub_pos,not_lt]
  exact ⟨fun h => le_antisymm h ((S.line i).above_ground _), fun h => h.le⟩

theorem doublet_indices :
    ∀ᶠ n : ℕ in atTop, ∀ S : RowSpectrum Colour n,
      Modular.window S ⟨2,0,0⟩ = ({i | (S.line i).energy = ringFirst Colour n} : Finset _) := by
  have ha : (⟨2,0,0⟩ : Label).rate = 2*π/15 := by
    norm_num [Label.rate,Label.height,number]
    ring
  have hp : (⟨2,0,0⟩ : Label).momentum = 0 := by simp [Label.momentum,Label.spin]
  filter_upwards [only_two (show (1:ℝ) < 4.6 by norm_num),
    first_below (show 2*π/15 < 1 by linarith [pi_lt_four]),
    first_momentum (show 0 < (1/20:ℝ) by norm_num),vacuum_indices,eventually_gt_atTop 0]
      with m hm hl he hv hm'
  intro S
  ext i
  rw [mem_filter, and_iff_right (mem_univ _)]
  constructor
  · intro hi
    have h₁ := ((mem_window S _ i).mp hi).1
    rw [ha] at h₁
    have h₂ : (ringVacuum Colour m).energy < (S.line i).energy := by
      by_contra! h
      have h₃ : i ∈ Modular.window S origin := by
        rw [hv S]
        exact mem_filter.mpr ⟨mem_univ _, le_antisymm h ((S.line i).above_ground _)⟩
      have h₄ := ((mem_window S _ i).mp h₃).1
      rw [origin_rate] at h₄
      linarith [(abs_le.mp h₁).1,(abs_le.mp h₄).2,pi_gt_three]
    obtain ⟨j,k,_,hj,hk,hs⟩ := hm S
    by_contra hh
    have h₃ := hs i (fun h => hh (h ▸ hj)) (fun h => hh (h ▸ hk)) h₂
    linarith [(abs_le.mp h₁).2,pi_lt_four]
  intro hi
  have hh := (S.first_index (by decide) hm').1.trans_eq hi.symm
  have h := he (S.line i) (div_pos (sub_pos.mpr hh) (velocity_pos ell_pos.le ell_upper))
  have h₁ := h.resolve_right (by linarith [hl _ hi])
  rw [mem_window,Label.Matches,ha,hp,h₁.2,mul_zero]
  exact ⟨h₁.1,rfl⟩

/-- Sum of squares of matrix elements of the one-site spin from E₀ to E₁.
Only exact eigenvalues appear in this definition. -/
def doubletWeight (S : RowSpectrum Colour n) (f : Colour → ℝ) :=
  ∑ i ∈ {i | (S.line i).energy = (ringVacuum Colour n).energy},
    ∑ j ∈ {j | (S.line j).energy = ringFirst Colour n}, ‖S.spin f i j‖^2

theorem doublet_table :
    ∀ᶠ n : ℕ in atTop, ∀ [NeZero n] (S : RowSpectrum Colour n) (f : Colour → ℝ) (A : ℝ),
      table S f A (origin,⟨2,0,0⟩) = doubletWeight S f / A := by
  filter_upwards [vacuum_indices,doublet_indices] with m hm he
  intro _ S f A
  simp only [table,hm S,he S,doubletWeight]

theorem doublet_upper (hf : ∑ i, f i = 0) (hv : spinVariance f = 1) :
    ∃ B : ℝ, 0 < B ∧ ∀ n : ℕ, ∀ [NeZero n] (S : RowSpectrum Colour n), S.Orthonormal →
      table S f (ceiling f γ₀ n) (origin,⟨2,0,0⟩) ≤ B := by
  have h := spin_reference hf hv
  obtain ⟨T,hT,ht⟩ := ceiling_matrix h.record_exp h.decay_exp h.subcritical
    (r := 1) (B := 1) one_pos one_pos
  refine ⟨blockBound T ((9/10:ℝ)+γ₀) 0 (2/15),by unfold blockBound; positivity,?_⟩
  intro m _ S ho
  have hb := ht _ hf hv m (NeZero.pos m) m (by simp) (by simp) S ho
    (0+1) (2/15+1) 1 (by norm_num) (by norm_num) one_pos le_rfl
  simpa using table_bound S (ceiling_pos hf hv γ₀ (NeZero.pos m)) hT h.positive
    (show (0:ℝ) ≤ 2/15 by norm_num) hb {origin} {⟨2,0,0⟩}
    (by simp [energy_origin]) (by simp [first_magnetic_energy])

theorem doublet_weight (hf : ∑ i, f i = 0) (hv : spinVariance f = 1) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ [NeZero n] (S : RowSpectrum Colour n),
      S.Orthonormal →
      c * meanSpin normalization f n ≤ doubletWeight S f ∧
      doubletWeight S f ≤ C * meanSpin normalization f n := by
  obtain ⟨c,hc,hl⟩ := magnetic_weight hf hv
  obtain ⟨C,hC,hu⟩ := doublet_upper hf hv
  obtain ⟨D,hD,hd⟩ := all_lengths hf hv
  refine ⟨c,C*D,hc,by positivity,?_⟩
  filter_upwards [hl,doublet_table,eventually_gt_atTop 0] with m hm he hn
  intro _ S ho
  have hp := ceiling_pos hf hv γ₀ hn
  have h₁ := hm S ho
  have h₂ := hu m S ho
  rw [he S] at h₁ h₂
  exact ⟨(mul_le_mul_of_nonneg_left (mean_le_ceiling _ _ hn) hc.le).trans
    ((le_div_iff₀ hp).mp h₁),((div_le_iff₀ hp).mp h₂).trans
      ((mul_le_mul_of_nonneg_left (hd m hn) hC.le).trans_eq (by ring))⟩

end Quench.Potts.Three.Magnetic
end
