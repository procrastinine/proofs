module

public import Quench.Three.Characters.Mass
public import Quench.Potts.Rectangles.TiltEstimate
public import Quench.Potts.Rectangles.TiltContinuity
public import Quench.Potts.Rectangles.ThermalWindows

/-!
# Passing from level counts to the trace with two temperatures

At small tilt the scaled propagation energy is bounded below by an
affine function of the scaled rate. The heat trace at half the aspect
ratio then controls all the terms outside finitely many windows.
-/

@[expose] public section
noncomputable section

open Finset Filter Topology
namespace Quench.Potts.Three.Modular

open Spectral Real

variable {n : ℕ} {A w R ε : ℝ} {ι : Type*} {N : ι → ℕ} {f : Filter ι} {m : Label → ℕ}

theorem low_covered (D : ℝ) :
    ∃ F : Finset Label, ∀ᶠ n : ℕ in atTop,
      ∀ S : RowSpectrum Colour n, ∀ i, S.scaled normalization i ≤ D →
        i ∈ F.biUnion (window S) := by
  let s := Label.finite_below (D+1)
  refine ⟨s.toFinset,?_⟩
  filter_upwards [uniform_site D (by norm_num : (0:ℝ) < 1/20)] with n hn
  intro S i hi
  obtain ⟨a,ha,hp⟩ := hn (S.line i) hi
  refine mem_biUnion.mpr ⟨a,s.mem_toFinset.mpr ?_,(mem_window _ _ _).mpr ⟨ha,hp⟩⟩
  change a.rate ≤ D+1
  unfold RowSpectrum.scaled at hi
  linarith [(abs_le.mp ha).1]

theorem term_tail (S : RowSpectrum Colour n) (i : Fin n → Colour)
    (hn : 0 < n) (ha : 0 < A) (hw : |sinh (π*w)| ≤ 1/4)
    (hR : 2*(R+4) ≤ S.scaled normalization i) :
    term S A w i ≤ exp (-(A/2)*R) * term S (A/2) w i := by
  have h := calibrated.tilted_lower (ringVacuum Colour n) (S.line i) hn hw
  have hv := (ground_interval (ringVacuum Colour n) normalization hn).2
  rw [RowLine.gap_eq _ _ normalization] at h
  unfold RowLine.tiltedRate at h
  unfold RowSpectrum.scaled at hR
  unfold term RowSpectrum.scaled
  rw [← exp_add,exp_le_exp]
  linarith [mul_le_mul_of_nonneg_left h ha.le,mul_le_mul_of_nonneg_left hv ha.le,
    mul_le_mul_of_nonneg_left hR ha.le]

theorem mass_upper (ha : 0 < A) (hw : |sinh (π*w)| ≤ 1/4) (hε : 0 < ε) :
    ∃ F : Finset Label, ∀ᶠ n : ℕ in atTop, ∀ S : RowSpectrum Colour n,
      S.oblique normalization A w ≤ ∑ a ∈ F, mass S A w a + ε := by
  obtain ⟨U,hU,hu⟩ := calibrated.oblique_upper bounded_heat (half_pos ha)
  obtain ⟨R,_,hR⟩ := tilt_cutoff ha (div_pos hε hU)
  obtain ⟨F,hF⟩ := low_covered (2*(R+4))
  refine ⟨F,?_⟩
  filter_upwards [hF,eventually_gt_atTop 0] with n hn hn'
  intro S
  let G := F.biUnion (window S)
  unfold mass
  rw [← sum_biUnion (disjoint_windows S (F : Set Label)),oblique_sum,
    ← sum_add_sum_compl G (term S A w)]
  refine add_le_add le_rfl ?_
  calc
    _ ≤ ∑ i ∈ Gᶜ, exp (-(A/2)*R) * term S (A/2) w i := by
      refine sum_le_sum fun i hi => term_tail S i hn' ha hw ?_
      exact le_of_not_ge (fun h => (mem_compl.mp hi) (hn S i h))
    _ ≤ exp (-(A/2)*R) * S.oblique normalization (A/2) w := by
      rw [← mul_sum,oblique_sum]
      exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (subset_univ _)
        (fun i _ _ => (term_pos S _ _ i).le)) (exp_pos _).le
    _ ≤ ε := (mul_le_mul_of_nonneg_left (hu _ hn' S w hw) (exp_pos _).le).trans
      ((le_div_iff₀ hU).mp hR)

def transform (m : Label → ℕ) (A w : ℝ) := ∑' a : Label, m a * a.weight A w

theorem Agrees.thermal [f.NeBot] {S : ∀ i, RowSpectrum Colour (N i)} (h : Agrees f S m)
    (hn : Tendsto N f atTop)
    (ha : 0 < A) (hw : |sinh (π*w)| ≤ 1/4) :
    Summable (fun a : Label => m a * a.weight A w) ∧
    Tendsto (fun i => (S i).oblique normalization A w) f (𝓝 (transform m A w)) := by
  refine sum_of_windows (v := fun i a => mass (S i) A w a)
    (fun a => mul_nonneg (Nat.cast_nonneg _) (exp_pos _).le)
    (fun a => h.mass_limit A w a hn)
    (fun F => .of_forall fun i => mass_lower (S i) A w F) ?_
  intro ε hε
  obtain ⟨F,hF⟩ := mass_upper ha hw hε
  exact ⟨F,(hn.eventually hF).mono fun i hi => hi (S i)⟩

end Quench.Potts.Three.Modular
end
