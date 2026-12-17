import Kpz.ThermalState.Chain

/-!
# A cut in the middle of an open interval

Sites are numbered from zero, with centre `n+1` and endpoints `0` and
`2(n+1)`. We keep the energy on the middle half when differentiating
the rotation across the cut. Each discarded correlation then spans
at least a fixed fraction of the interval.
-/

noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.Frobenius Interval
namespace Kpz.ThermalState
open Kpz.Lax Kpz.LaxFamily Kpz.Setting Kpz.Yangian Finset
variable {N d n : ℕ} {G : LieAlg N} {V : Rep G (Fin d)} [NeZero d] {η : Bond d} {h : Two d} {σ : ℝ}

/-- Number of bonds on the interval of radius `n+1`. -/
abbrev edges (n : ℕ) := 2 * (n+1)

/-- Boundary layer removed at either end to define the interior energy. -/
abbrev margin (n : ℕ) := (n+1)/2

/-- The bond at the physical cut. -/
def middle (n : ℕ) : Fin (edges n) := ⟨n+1, by unfold edges; omega⟩

/-- The first site strictly to the right of the cut. -/
def cut (n : ℕ) := (middle n).succ

/-- The first site of the interior interval. -/
def innerLeft (n : ℕ) : Fin (edges n+1) :=
  ⟨margin n, by unfold edges margin; omega⟩

/-- The last site of the interior interval. -/
def innerRight (n : ℕ) : Fin (edges n+1) :=
  ⟨edges n - margin n, by omega⟩

lemma inner_le (n : ℕ) : innerLeft n ≤ innerRight n := by
  simp only [Fin.le_def, innerLeft, innerRight, edges, margin]
  omega

lemma innerLeft_lt_cut (n : ℕ) : innerLeft n < cut n := by
  simp only [Fin.lt_def, innerLeft, cut, Fin.val_succ, middle, margin]
  omega

lemma cut_le_innerRight (n : ℕ) : cut n ≤ innerRight n := by
  simp only [Fin.le_def, innerRight, cut, Fin.val_succ, middle, margin, edges]
  omega

/-- Separation of two sites, with sign, in lattice units. -/
def offset (i j : Fin n) : ℤ := (j.val : ℤ) - i.val

lemma offset_injective (i : Fin n) : Function.Injective (offset i) := by
  intro j k he
  unfold offset at he
  omega

lemma left_contains {z : ℤ} (hz : z.natAbs ≤ margin n) :
    z ∈ (Iio (cut n)).image (offset (innerLeft n)) := by
  have hx : 0 ≤ z + (margin n : ℤ) := by omega
  have hs : (z+margin n).toNat < edges n + 1 := by
    unfold edges margin
    unfold margin at hz hx
    omega
  refine mem_image.mpr ⟨⟨(z+margin n).toNat, hs⟩, ?_, ?_⟩
  · simp only [mem_Iio, Fin.lt_def, cut, Fin.val_succ, middle, margin]
    unfold margin at hz hx
    omega
  · simp only [offset, innerLeft]
    omega

lemma right_far {j : Fin (edges n+1)} (hj : j ∈ Iio (cut n)) :
    margin n ≤ (offset (innerRight n) j).natAbs := by
  simp only [mem_Iio, Fin.lt_def, cut, Fin.val_succ, middle] at hj
  simp only [offset, innerRight, margin, edges]
  omega

lemma offset_away {j : Fin (edges n+1)} (hj : j ∈ Iio (cut n)) :
    n ≤ 2 * (offset (innerRight n) j).natAbs := by
  have h := right_far hj
  unfold margin at h
  omega

/-- Configuration space of the growing open interval. -/
abbrev box (d n : ℕ) := Cfg d (edges n+1)

/-- Gibbs Hamiltonian on the growing open interval. -/
def chainH (η : Bond d) (n : ℕ) := η.HZ 0 (edges n+1)

/-- Left charge on the growing interval. -/
def chainQ (q : One d) (n : ℕ) := left (cut n) q

/-- Ordered Yangian charge on the growing interval. -/
def chainY (V : Rep G (Fin d)) (v : Fin N → ℝ) (n : ℕ) :=
  ordered V (V.act v) (edges n+1)

/-- The bonds between the two interior endpoints. -/
def interior (n : ℕ) := between (innerLeft n) (innerRight n)

/-- The interior energy. -/
def innerH (η : Bond d) (n : ℕ) := bondEnergy η (interior n)

/-- Spin difference across the interior. -/
def innerSpin (q : One d) (n : ℕ) := loc (innerLeft n) q - loc (innerRight n) q

/-- Spin difference at the physical ends. -/
def endSpin (q : One d) (n : ℕ) :=
  loc (0 : Fin (edges n+1)) q - loc (Fin.last (edges n)) q

/-- A physical bond term translated to the chosen site. -/
def chainBond (η : Bond d) {n : ℕ} (j : Fin (edges n)) :=
  η.bondF 0 (edges n+1) (j.val : ℤ)

/-- A single bond current, with the convention for flow out of the left half. -/
def chainJ (η : Bond d) (q : One d) (n : ℕ) :=
  -spinDeriv (chainBond η (middle n)) (loc (middle n).castSucc q)

/-- The overlap in the finite free interval, with the ordinary product of the
local current and the sum over ordered pairs. -/
def chainOverlap (V : Rep G (Fin d)) (η : Bond d) (v : Fin N → ℝ) (β : ℝ) (n : ℕ) :=
  gibbs (chainH η n) β (chainJ η (V.act v) n * chainY V v n)

theorem chain_current (he : η.h = toCfg h) (hi : Invariant V h) (v : Fin N → ℝ) (n : ℕ) :
    current (chainH η n) (chainQ (V.act v) n) = chainJ η (V.act v) n :=
  current_left he hi v (middle n)

theorem chain_overlap (he : η.h = toCfg h) (hi : Invariant V h) (v : Fin N → ℝ) (β : ℝ) :
    chainOverlap V η v β =
      fun n => overlap (chainH η n) (chainQ (V.act v) n) (chainY V v n) β := by
  funext n
  rw [chainOverlap, overlap, chain_current he hi v]

theorem chain_Hermitian (η : Bond d) (n : ℕ) :
    (chainH η n)ᴴ = chainH η n := η.HZ_conjTranspose _ _

end Kpz.ThermalState
