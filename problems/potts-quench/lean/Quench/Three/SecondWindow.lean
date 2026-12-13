module

public import Quench.Three.Characters.Descendants
public import Quench.Three.Degeneracy

/-!
# The single neutral line above the magnetic doublet

The bulk-subtracted scaled energy lies between four and five.
In this interval the integer grid allows just the thermal label.
The character coefficient proves existence as well as simplicity.
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Potts.Three.Second

open Matrix Real Spectral Quench.Potts.Three.Modular
open scoped Classical

variable {n : ℕ} {r e : ℝ}

def thermal : Label := ⟨1,0,0⟩

theorem rate : thermal.rate = 22*π/15 := by
  norm_num [thermal,Label.rate,Label.height,number]
  ring

theorem momentum : thermal.momentum = 0 := by
  simp [thermal,Label.momentum,Label.spin]

theorem range_of_match {p : ℝ} (h : thermal.Matches r p) :
    4 < r ∧ r < 5 := by
  have hh := abs_le.mp h.1
  rw [rate] at hh
  constructor <;> linarith [pi_gt_three,pi_lt_d2]

theorem unique_label {a : Label} (h : |r-a.rate| ≤ 1/20) (hl : 4 < r) (hu : r ≤ 5) :
    a = thermal := by
  rw [Label.rate,abs_le] at h
  have h₁ : 2 < a.height := by
    by_contra! hh
    have he : (a.height : ℝ) ≤ 2 := by exact_mod_cast hh
    nlinarith [pi_lt_four,pi_pos]
  have h₂ : a.height < 28 := by
    by_contra! hh
    have he : (28:ℝ) ≤ a.height := by exact_mod_cast hh
    nlinarith [pi_gt_three]
  rcases a with ⟨i,j,k⟩
  fin_cases i <;> norm_num [thermal,Label.height,number] at h₁ h₂ ⊢ <;> omega

theorem in_strip :
    ∀ᶠ n : ℕ in atTop, ∀ L : RowLine Colour (finRotate n),
      4 < n*L.rate normalization → n*L.rate normalization ≤ 5 →
        thermal.Matches (n*L.rate normalization) (n*L.momentum) := by
  filter_upwards [uniform_site 5 (show (0:ℝ) < 1/20 by norm_num)] with n hn
  intro L hl hu
  obtain ⟨a,ha,hp⟩ := hn L hu
  obtain rfl := unique_label ha hl hu
  exact ⟨ha,hp⟩

theorem singleton :
    ∀ᶠ n : ℕ in atTop, ∀ S : RowSpectrum Colour n,
      ∃ i, Modular.window S thermal = {i} := by
  filter_upwards [stable_descendants 1 0 0] with n hn
  intro S
  apply Finset.card_eq_one.mp
  change Modular.multiplicity S ⟨1,0,0⟩ = 1
  rw [hn,descendant_zero]
  decide

def scaled (n : ℕ) (x : ℝ) := n*((x-n*bulkEnergy Colour)/velocity ell)

theorem scaled_eq (L : RowLine Colour (finRotate n)) :
    scaled n L.energy = n*L.rate normalization := by
  rw [scaled,calibrated.rate_eq]

theorem increasing (hn : 0 < n) : StrictMono (scaled n) := by
  intro x y h
  exact mul_lt_mul_of_pos_left (div_lt_div_of_pos_right (sub_lt_sub_right h _)
    (velocity_pos ell_pos.le ell_upper)) (by positivity)

theorem isolation :
    ∀ᶠ n : ℕ in atTop, ∀ S : RowSpectrum Colour n, ∃ i,
      Modular.window S thermal = {i} ∧ ringFirst Colour n < (S.line i).energy ∧
      ∀ k, ringFirst Colour n < (S.line k).energy → k ≠ i → 5 < S.scaled normalization k := by
  filter_upwards [only_two (show (4:ℝ) < 4.6 by norm_num),
    first_limit.eventually (gt_mem_nhds (show 2*π/15 < 4 by linarith [pi_lt_four])),
    singleton,in_strip,eventually_gt_atTop 0] with n ht hf hs hm hn
  intro S
  obtain ⟨i,hi⟩ := hs S
  obtain ⟨a,b,_,ha,hb,h⟩ := ht S
  have hh := range_of_match ((mem_window S thermal i).mp (by rw [hi];simp))
  have hfirst : scaled n (ringFirst Colour n) < 4 := hf
  refine ⟨i,hi,(increasing hn).lt_iff_lt.mp ?_,fun k hk hki => ?_⟩
  · rw [scaled_eq]
    exact hfirst.trans hh.1
  have hka : k ≠ a := fun e => hk.ne (ha.symm.trans (congrArg (fun u => (S.line u).energy) e.symm))
  have hkb : k ≠ b := fun e => hk.ne (hb.symm.trans (congrArg (fun u => (S.line u).energy) e.symm))
  have hlow := h k hka hkb ((S.first_index (by decide) hn).1.trans hk)
  by_contra! hu
  have hmem := (mem_window S thermal k).mpr (hm (S.line k) hlow hu)
  exact hki (mem_singleton.mp (hi ▸ hmem : k ∈ ({i} : Finset _)))

end Quench.Potts.Three.Second
end
