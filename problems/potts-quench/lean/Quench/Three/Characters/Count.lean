module

public import Quench.Three.Characters.Match
public import Quench.Potts.Rectangles.ObliqueTrace

/-!
# Bounded integer multiplicities of joint energy and momentum windows

A heat-trace bound at one fixed aspect ratio suffices for compactness
of the collection of multiplicities in all the windows.
-/

@[expose] public section
noncomputable section

open Finset Filter Topology
namespace Quench.Potts.Three.Modular

open Spectral Real
open scoped Classical

variable {n : ℕ} (S : RowSpectrum Colour n) (a : Label)
  {ι : Type*} {N : ι → ℕ} {f : Filter ι}

def window : Finset (Fin n → Colour) :=
  {i | a.Matches (S.scaled normalization i) (n*(S.line i).momentum)}

def multiplicity : ℕ := #(window S a)

theorem mem_window (i : Fin n → Colour) :
    i ∈ window S a ↔ a.Matches (S.scaled normalization i) (n*(S.line i).momentum) := by
  simp [window]

theorem disjoint_windows (s : Set Label) : s.PairwiseDisjoint (window S) := by
  intro a _ b _ h
  apply disjoint_left.mpr
  intro i hi hj
  exact h (((mem_window S a i).mp hi).unique ((mem_window S b i).mp hj))

theorem upper_count : ∃ M : ℕ, ∀ n : ℕ, 0 < n → ∀ S : RowSpectrum Colour n,
    multiplicity S a ≤ M := by
  obtain ⟨U,_,hu⟩ := calibrated.torus_upper bounded_heat one_pos
  let c := exp (-(a.rate+1))
  have hc : 0 < c := exp_pos _
  refine ⟨⌈U/c⌉₊,fun n hn S => ?_⟩
  have h₀ : (multiplicity S a:ℝ) * c ≤ U := by
    specialize hu n hn
    rw [calibrated.torus_sum S] at hu
    refine le_trans ?_ ((sum_le_sum_of_subset_of_nonneg (subset_univ (window S a))
      (fun _ _ _ => (exp_pos _).le)).trans hu)
    rw [multiplicity,← nsmul_eq_mul,← sum_const]
    refine sum_le_sum fun i hi => exp_le_exp.mpr ?_
    have hr := ((mem_window S a i).mp hi).1
    unfold RowSpectrum.scaled at hr
    linarith [(abs_le.mp hr).2]
  exact_mod_cast ((le_div_iff₀ hc).mpr h₀).trans (Nat.le_ceil _)

/-- Pointwise agreement with the integer multiplicities is required only
eventually for each fixed label. -/
def Agrees (f : Filter ι) (S : ∀ i, RowSpectrum Colour (N i)) (m : Label → ℕ) : Prop :=
  ∀ a : Label, ∀ᶠ i in f, multiplicity (S i) a = m a

theorem compact_counts (u : Ultrafilter ι) (S : ∀ i, RowSpectrum Colour (N i))
    (hn : Tendsto N u atTop) : ∃ m, Agrees u S m := by
  unfold Agrees
  apply Classical.axiomOfChoice (r := fun a k => ∀ᶠ i in u, multiplicity (S i) a = k)
  intro a
  obtain ⟨M,hM⟩ := upper_count a
  let g := fun i => multiplicity (S i) a
  have hg : (↑(u.map g) : Filter ℕ) ≤ 𝓟 (Set.Iic M) := by
    rw [Ultrafilter.coe_map,le_principal_iff]
    exact (hn.eventually (eventually_gt_atTop 0)).mono fun i hi => hM _ hi (S i)
  obtain ⟨k,_,hk⟩ := (Set.finite_Iic M).isCompact.ultrafilter_le_nhds _ hg
  rw [Ultrafilter.coe_map,nhds_discrete] at hk
  exact ⟨k,tendsto_pure.mp hk⟩

end Quench.Potts.Three.Modular
end
