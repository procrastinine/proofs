module

public import Quench.Three.SecondWindow

/-!
# The next distinct eigenvalue of the three-state Hamiltonian

The lowest energy strictly above the doublet is simple, neutral and
translation invariant. Its gap is asymptotically six times the first
gap. All statements concern the unreduced configuration matrix.
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Potts.Three.Second

open Matrix Real Spectral Quench.Potts.Three.Modular
open scoped Classical

variable {n : ℕ} {r e : ℝ}

def above (n : ℕ) := {x : ℝ | ringFirst Colour n < x ∧
  ∃ y : (Fin n → Colour) → ℂ, y ≠ 0 ∧ (H (finRotate n)).map Complex.ofReal *ᵥ y = (x:ℂ) • y}

def energy (n : ℕ) := sInf (above n)

theorem identified :
    ∀ᶠ n : ℕ in atTop, IsLeast (above n) (energy n) ∧
      Module.finrank ℂ (energySpace Colour n (energy n)) = 1 ∧
      ∃ L : RowLine Colour (finRotate n), L.energy = energy n ∧
        thermal.Matches (n*L.rate normalization) (n*L.momentum) := by
  filter_upwards [isolation,eventually_gt_atTop 0] with n h hn
  obtain ⟨S⟩ := row_spectrum Colour n
  obtain ⟨i,hi,hh,hu⟩ := h S
  have hm := (Modular.mem_window S thermal i).mp (by rw [hi];simp)
  have hmin (k) (hg : ringFirst Colour n < (S.line k).energy) (hk : k ≠ i) :
      (S.line i).energy < (S.line k).energy := by
    apply (increasing hn).lt_iff_lt.mp
    rw [scaled_eq,scaled_eq]
    exact (range_of_match hm).2.trans (hu k hg hk)
  have he : IsLeast (above n) (S.line i).energy := by
    refine ⟨⟨hh,(S.line i).v,(S.line i).ne,(S.line i).H_action⟩,?_⟩
    rintro x ⟨hx,y,hy,hy'⟩
    obtain ⟨k,rfl⟩ := S.energy_index hy hy'
    rcases eq_or_ne k i with rfl|hk
    · exact le_rfl
    exact (hmin _ hx hk).le
  rw [energy,he.csInf_eq]
  refine ⟨he,?_,S.line i,rfl,hm⟩
  have hw : ({k | (S.line k).energy = (S.line i).energy} : Finset _) = {i} := by
    ext k
    simp only [mem_filter,mem_univ,true_and,mem_singleton]
    constructor
    · intro he'
      by_contra hk
      exact (hmin k (hh.trans_eq he'.symm) hk).ne' he'
    rintro rfl
    exact rfl
  rw [S.energy_dimension,hw,card_singleton]

theorem neutral :
    ∀ᶠ n : ℕ in atTop, ∃ L : Level n, L.energy = energy n ∧
      L.Neutral ∧ L.momentum = 0 := by
  filter_upwards [identified,thermal.matching_sector,eventually_gt_atTop 0] with n h hs hn
  obtain ⟨_,_,L,he,hm⟩ := h
  obtain ⟨K,hk,hp⟩ := same_level L
  have hr : K.rate normalization = L.rate normalization := by
    rw [calibrated.rate_eq,calibrated.rate_eq,hk]
  have ht : thermal.Matches (n*K.rate normalization) (n*K.momentum) := by
    rwa [hr,hp]
  refine ⟨K,hk.trans he,(hs K ht).mpr (.inr rfl),?_⟩
  have he' := ht.2.trans momentum
  exact (mul_eq_zero.mp he').resolve_left (by positivity)

theorem scaled_limit :
    Tendsto (fun n => scaled n (energy n)) atTop (𝓝 (22*π/15)) := by
  rw [← rate,Metric.tendsto_nhds]
  intro ε he
  filter_upwards [identified,thermal.matching_near (half_pos he)] with n h hn
  obtain ⟨_,_,L,hL,hm⟩ := h
  rw [Real.dist_eq,← hL,scaled_eq]
  exact (hn L hm).trans_lt (half_lt_self he)

theorem gap :
    Tendsto (fun n : ℕ => n * (energy n - (ringVacuum Colour n).energy))
      atTop (𝓝 (12*π*√3/5)) := by
  have h := (scaled_limit.add vacuum_limit).mul_const (velocity ell)
  rw [show (22*π/15+2*π/15)*velocity ell = 12*π*√3/5 by rw [speed];ring] at h
  refine h.congr fun n => ?_
  rw [scaled,calibrated.rate_eq,(ringVacuum Colour n).line_energy]
  have hv := (velocity_pos ell_pos.le ell_upper).ne'
  field_simp
  ring

theorem ratio :
    Tendsto (fun n : ℕ => (energy n - (ringVacuum Colour n).energy) /
      (ringFirst Colour n - (ringVacuum Colour n).energy)) atTop (𝓝 6) := by
  have h := gap.div Three.gap (by positivity)
  rw [show 12*π*√3/5/(2*π*√3/5) = 6 by field_simp;ring] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact mul_div_mul_left _ _ (by positivity)

end Quench.Potts.Three.Second
end
