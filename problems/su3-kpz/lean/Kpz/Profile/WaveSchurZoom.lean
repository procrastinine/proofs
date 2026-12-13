module

public import Kpz.Profile.WaveSchurRight

/-!
# Testing a shrinking grid on every sequence of sites
-/

@[expose] public section

noncomputable section

open Real Filter Set Finset
open scoped Topology

namespace Kpz.Profile.Schur

open Axis


/-- One common ultrafilter for the grid, the recurrence and all its
primitives. Only convergence of the mesh to zero is imposed. -/
structure Zoom (ι : Type*) where
  U : Ultrafilter ι
  grid : ι → Mesh
  fine : Tendsto (fun i => (grid i).h) U (𝓝 0)

namespace Zoom

variable {ι : Type*} (A : Zoom ι)

/-- The last site before x, or the left endpoint if there is none. -/
def atSite (x : ℝ) (i : ι) := ⌊2*(A.grid i).L + x / (A.grid i).h⌋₊

def Track (x : ℝ) (n : ι → ℕ) :=
  Tendsto (fun i => (A.grid i).s (n i)) A.U (𝓝 x)

def Shows (f : ι → ℕ → ℝ) (F : ℝ → ℝ) :=
  ∀ x n, A.Track x n → Tendsto (fun i => f i (n i)) A.U (𝓝 (F x))

def derivative (f : ι → ℕ → ℝ) (i : ι) (n : ℕ) :=
  (f i (n+1)-f i n)/(A.grid i).h

def profile (f : ι → ℕ → ℝ) (x : ℝ) :=
  limUnder (A.U : Filter ι) (fun i => f i (A.atSite x i))

lemma room (x : ℝ) : ∀ᶠ i in A.U, (A.grid i).s 0 < x := by
  have ht := ((A.fine.pow 2).const_mul x)
  rw [zero_pow (by decide : 2 ≠ 0),mul_zero] at ht
  filter_upwards [ht.eventually_const_lt (by norm_num : (-2:ℝ) < 0)] with i hi
  have hh := (A.grid i).pos
  rwa [Mesh.s_zero, div_lt_iff₀ (by positivity)]

lemma atSite_track (x : ℝ) : A.Track x (A.atSite x) := by
  apply Metric.tendsto_nhds.2
  intro ε hε
  filter_upwards [A.room x,A.fine.eventually_lt_const hε] with i hi hh
  let B := A.grid i
  let y := 2*B.L + x/B.h
  have hp := B.pos
  have he : B.h*y = x-B.s 0 := by
    rw [show y = 2*B.L + x/B.h from rfl, mul_add, mul_div_cancel₀ _ hp.ne', Mesh.s]
    simp only [Nat.cast_zero]
    ring
  have hy : 0 ≤ y := nonneg_of_mul_nonneg_right (he.symm ▸ (sub_nonneg.mpr hi.le)) hp
  have ha := mul_le_mul_of_nonneg_left (Nat.floor_le hy) hp.le
  have hb := mul_lt_mul_of_pos_left (Nat.lt_floor_add_one y) hp
  rw [he] at ha hb
  rw [Real.dist_eq]
  change |B.s ⌊y⌋₊ - x| < ε
  change B.h < ε at hh
  rw [Mesh.s, Nat.cast_zero] at ha hb
  rw [Mesh.s,abs_lt]
  constructor <;> linarith only [ha,hb,hh,hε]

variable {A : Zoom ι} {x : ℝ} {n : ι → ℕ}

lemma Track.next (h : A.Track x n) : A.Track x (fun i => n i+1) := by
  unfold Track at *
  simp only [Mesh.step]
  simpa only [add_zero] using h.add A.fine

lemma Track.index_pos (h : A.Track x n) : ∀ᶠ i in A.U, 0 < n i := by
  filter_upwards [h.eventually_const_lt (sub_one_lt x),A.room (x-1)] with i hi hs
  exact (A.grid i).increases.lt_iff_lt.mp (hs.trans hi)

lemma Track.bound (h : A.Track x n) :
    ∀ᶠ i in A.U, |(A.grid i).s (n i)| < |x|+1 :=
  h.abs.eventually_lt_const (lt_add_one _)

lemma exists_limit {u : ι → ℝ} {U : Ultrafilter ι} {B : ℝ}
    (hb : ∀ᶠ i in U, |u i| ≤ B) :
    Tendsto u U (𝓝 (limUnder (U : Filter ι) u)) := by
  apply tendsto_nhds_limUnder
  have hm : Icc (-B) B ∈ U.map u := by
    rw [Ultrafilter.mem_map]
    exact hb.mono (fun _ hi => abs_le.mp hi)
  obtain ⟨r,_,hr⟩ := isCompact_iff_ultrafilter_le_nhds'.mp isCompact_Icc (U.map u) hm
  exact ⟨r,hr⟩

end Zoom

end Kpz.Profile.Schur

