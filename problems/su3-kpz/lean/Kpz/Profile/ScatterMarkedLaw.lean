import Kpz.Profile.ScatterMarkBounds

/-!
# The signed Poisson law at a Fourier test point

The classical list retains exactly the marks below the continuum
threshold, so its expectation does not involve N. The quantum list
uses the other threshold on the same probability space. Every
retained quantum mark has an actual positive integer width and the
requested orientation.
-/

noncomputable section

open Set Matrix MeasureTheory

namespace Kpz.Profile.Scatter.Cell

variable {d : ℕ} {C : Cutoff} {ε N R B D : ℝ}

def label (he : 0 < ε) (p : Mark d) : RowLabel :=
  ⟨rapidity p, min (3 * ε) (max (ε / 2) p.1.2.1), by positivity⟩

def markHeight (p : Mark d) := height p.1.1.1

def forward (d : ℕ) : Set (Mark d) := {p | p.1.1.2 = true}

def markIndex (he : 0 < ε) (N : ℝ) (p : Mark d) : RowIndex d × Bool :=
  ((p.1.1.1, width N (label he p) - 1), p.1.1.2)

lemma label_in_slab (he : 0 < ε) (p : Mark d) : (label he p).r ∈ slab ε :=
  ⟨le_min (by linarith) (le_max_left _ _), min_le_left _ _⟩

lemma measurable_width (d : ℕ) (he : 0 < ε) :
    Measurable (fun p : Mark d => (label he p).r) := by
  simp only [label]
  fun_prop

lemma measurable_height (d : ℕ) : Measurable (markHeight (d := d)) :=
  (Measurable.of_discrete (f := height (d := d))).comp
    (measurable_fst.comp (measurable_fst.comp measurable_fst))

lemma measurable_forward (d : ℕ) : MeasurableSet (forward d) :=
  (measurable_snd.comp (measurable_fst.comp measurable_fst)) (measurableSet_singleton true)

lemma measurable_markIndex (d : ℕ) (he : 0 < ε) (N : ℝ) :
    Measurable (markIndex (d := d) he N) := by
  have hw := measurable_width d he
  unfold markIndex width
  fun_prop

namespace Window

variable (w : Window C d B ε N) {x t : ℝ} {p : Mark d}

include w

lemma active_band (hp : p ∈ under (quantumRate C d ε N x t)) : p.1.2.1 ∈ band ε N := by
  by_contra h
  have hq := (off_support C d (markHeight p) w.positive w.scale w.wide h x t p.1.2.2).1
  have h₀ : quantumRate C d ε N x t p.1 = 0 := by
    change part p.1.1.2 (quantum C d (markHeight p) ε N x t p.1.2.1 p.1.2.2) = 0
    rw [hq, part_zero]
  exact (lt_irrefl (0 : ℝ)) ((hp.2.1.trans hp.2.2).trans_eq h₀)

lemma active_label (hp : p ∈ under (quantumRate C d ε N x t)) :
    (label w.positive p).r = p.1.2.1 := by
  have h := in_slab w.scale w.wide (w.active_band hp)
  simp only [label, max_eq_right h.1, min_eq_right h.2]

lemma active_width (hp : p ∈ under (quantumRate C d ε N x t)) :
    1 ≤ width N (label w.positive p) ∧ (width N (label w.positive p) : ℝ) ≤ N := by
  have h := (band_bounds w.positive w.small w.scale w.wide (w.active_band hp)).2.2
  rw [width, w.active_label hp]
  exact ⟨by exact_mod_cast h.1, h.2⟩

end Window

variable [NeZero d] [NeZero (d - 1)] (Q : Matrix (Fin d) (Fin d) ℂ)

def profile (C : Cutoff) (hb : 1 ≤ B) (ε x t : ℝ) :=
  if he : 0 < ε then
    let ρ := law d hb ε x t
    ∫ s, classicalSample (under (classicalRate C d ε x t)) (forward d)
      markHeight (label he) Q s ∂sampleLaw ρ.mass ρ.normalize
  else 0

def Window.distribution (w : Window C d B ε N) (hR : 0 < R) (hD : 16 * d * B ≤ D)
    (x t : ℝ) : CoupledDistribution (Mark d) Q (profile Q C w.bounds.one) 6 D N ε R x t where
  r := (law d w.bounds.one ε x t).mass
  ν := (law d w.bounds.one ε x t).normalize
  a := markHeight
  l := label w.positive
  A := under (quantumRate C d ε N x t)
  B := under (classicalRate C d ε x t)
  P := forward d
  W := mismatch (quantumRate C d ε N x t) (classicalRate C d ε x t)
  heights := measurable_height d
  widths := measurable_width d w.positive
  small p := (slab_bounds w.positive w.small (label_in_slab w.positive p)).2
  band p _ := label_in_slab w.positive p
  matched _ hp := matched hp
  active := under_measurable (w.classical_density x t).measurable
  marks := w.marks x t hR hD
  classical_law := by rw [profile, dite_eq_left w.positive]
  lower p := height_pos _
  upper p := (height_lt _).le
  sign := measurable_forward d
  quantum := under_measurable (w.quantum_density x t).measurable
  width_le _ hp := (w.active_width hp).2
  idx := markIndex w.positive N
  index := measurable_markIndex d w.positive N
  idx_height _ _ := rfl
  idx_width _ hp := Nat.sub_add_cancel (w.active_width hp).1
  idx_sign _ _ := Iff.rfl

end Kpz.Profile.Scatter.Cell
