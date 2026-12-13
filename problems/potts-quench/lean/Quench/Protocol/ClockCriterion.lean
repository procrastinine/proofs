module

public import Quench.Protocol.PaddedClock

/-!
# Universality on a fixed clock

The clock can be arbitrarily short. Agreement of separated words
is equivalent to vanishing mean square discrepancy of the switched
experiments on a mesh refining at any rate with the family. One
can also use the countable set of individual experiments on all
meshes of a prescribed refining sequence. For a single family the
same statements hold in the Cauchy form.
-/

@[expose] public section
noncomputable section

open Filter Set Topology Complex

namespace Quench.Protocol

variable {ι ζ κ : Type*} [Fintype κ] {l : Filter ι} {T : ℝ}

namespace Family

variable (A B : Family ι κ)

def reindex (A : Family ι κ) (g : ζ → ι) : Family ζ κ where
  space j := A.space (g j)
  normed j := A.normed (g j)
  inner j := A.inner (g j)
  finite j := A.finite (g j)
  ref j := A.ref (g j)
  marks j := A.marks (g j)
  C := A.C
  b := A.b
  cap j := A.cap (g j)

def discrepancy (T : ℝ) (N : ι → ℕ) {m : ℕ} (a : Fin m → κ) :=
  (timeGrid (width T (2*m)) (2*m) N).meanSquare
    (fun i u => A.clock T a i u - B.clock T a i u)

def setting (T : ℝ) {m : ℕ} (a : Fin m → κ) (k : ℕ) (j : Fin (2*m) → Fin (k+1))
    (i : ι) := A.clock T a i (ticks (width T (2*m)) k j)

variable [l.NeBot] [l.IsCountablyGenerated]

theorem clock_iff (hT : 0 < T) :
    (∀ (m : ℕ) (a : Fin m → κ), ∀ u ∈ timeCube (width T (2*m)) (2*m),
      Tendsto (fun i => A.clock T a i u - B.clock T a i u) l (𝓝 0)) ↔
    Words l (fun i => A.data i - B.data i) := by
  constructor
  · intro h m a x hx
    refine A.word_from_arcs B a (fun S => ⟨_,width_pos hT (2*m),?_⟩) hx
    intro s hs
    simpa only [clock_ray,Pi.sub_apply] using h m a _ (S.dilation_mem a hs)
  intro hd m a u _
  exact (A.clocks_compare B hd T a).tendstoLocallyUniformlyOn.tendsto_at (mem_univ u)

theorem mean_square_iff {N : ι → ℕ} (hT : 0 < T) (hn : Tendsto N l atTop) :
    (∀ (m : ℕ) (a : Fin m → κ), Tendsto (A.discrepancy B T N a) l (𝓝 0)) ↔
    Words l (fun i => A.data i - B.data i) := by
  constructor
  · intro h
    apply (A.clock_iff B hT).mp
    intro m a
    exact (timeGrid (width T (2*m)) (2*m) N).pointwise_of_mean
      (timeGrid_samples (width_pos hT _) hn _)
      ((A.stable_clock T a).sub (B.stable_clock T a)) (h m a)
  intro h m a
  exact (timeGrid (width T (2*m)) (2*m) N).mean_of_local isCompact_Icc
    (timeGrid_supported (width_pos hT _) _ _) (A.clocks_compare B h T a)

theorem countable_iff {N : ℕ → ℕ} (hT : 0 < T) (hn : Tendsto N atTop atTop) :
    (∀ (m : ℕ) (a : Fin m → κ) (k : ℕ) (j : Fin (2*m) → Fin (N k+1)),
      Tendsto (fun i => A.setting T a (N k) j i - B.setting T a (N k) j i) l (𝓝 0)) ↔
    Words l (fun i => A.data i - B.data i) := by
  constructor
  · intro h
    apply (A.clock_iff B hT).mp
    intro m a
    exact (timeGrid (width T (2*m)) (2*m) N).pointwise_of_points
      (timeGrid_samples (width_pos hT _) hn _)
      ((A.stable_clock T a).sub (B.stable_clock T a)) (h m a)
  intro h m a k j
  exact (A.clock_iff B hT).mpr h m a _ (ticks_mem (width_pos hT _) j)

theorem countable_limits_iff {N : ℕ → ℕ} (hT : 0 < T) (hn : Tendsto N atTop atTop) :
    (∀ (m : ℕ) (a : Fin m → κ) (k : ℕ) (j : Fin (2*m) → Fin (N k+1)),
      HasLimit l (A.setting T a (N k) j)) ↔ WordLimits l A.data := by
  simp only [wordLimits_iff,hasLimit_iff]
  exact (A.reindex (Prod.fst : ι × ι → ι)).countable_iff (A.reindex Prod.snd) hT hn

theorem mean_square_limits_iff {N : ι × ι → ℕ} (hT : 0 < T)
    (hn : Tendsto N (l ×ˢ l) atTop) :
    (∀ (m : ℕ) (a : Fin m → κ), Tendsto
      ((A.reindex Prod.fst).discrepancy (A.reindex Prod.snd) T N a) (l ×ˢ l) (𝓝 0)) ↔
    WordLimits l A.data := by
  rw [wordLimits_iff]
  exact (A.reindex Prod.fst).mean_square_iff (A.reindex Prod.snd) hT hn

end Family

end Quench.Protocol
end
