module

public import Mbl.Sun.AvalancheVolume
public import Mbl.Sun.Energy

/-!
# The contribution of each spin to the conserved energy

The projection of a given spin onto the invariant subspace pairs with
the total Hamiltonian to give exactly its own field. The sign of each
later spin has zero overlap with the given sign. Its contribution to
the projected overlap is therefore controlled by its memory deficit.
-/

@[expose] public section

noncomputable section

namespace Mbl.Sun.Sequence

open Matrix Mbl.Memory Avalanche Filter
open scoped Matrix.Norms.L2Operator Topology

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The sign of bit i in volume n. Spin indices start at zero. -/
def siteSign (ι : Type) [DecidableEq ι] (i n : ℕ) : Matrix (States ι n) (States ι n) ℂ :=
  test (fun x => bit n x i)

omit [Fintype ι] in
lemma siteSign_hermitian (i n : ℕ) : (siteSign ι i n).IsHermitian := test_hermitian _

lemma siteSign_square (i n : ℕ) : siteSign ι i n * siteSign ι i n = 1 := test_square _

omit [Fintype ι] in
lemma siteSign_new (n : ℕ) : siteSign ι (n+1) (n+1) = spin (States ι n) := by
  have he : (fun x : States ι (n+1) => bit (n+1) x (n+1)) = (fun x => x.2) := by
    funext x
    change (if n+1 = n+1 then x.2 else bit n x.1 (n+1)) = _
    rw [ite_eq_left rfl]
  unfold siteSign
  rw [he]
  rfl

omit [Fintype ι] in
lemma siteSign_old {i n : ℕ} (h : i ≤ n) :
    siteSign ι i (n+1) = extend (siteSign ι i n) := by
  have he : (fun x : States ι (n+1) => bit (n+1) x i) = (fun x => bit n x.1 i) :=
    funext (bit_step h)
  unfold siteSign
  rw [he]
  exact (extend_diag (fun x => polarity (bit n x i))).symm

lemma siteSign_pair {i j n : ℕ} (hij : i < j) (hjn : j ≤ n) :
    tracePair (siteSign ι i n) (siteSign ι j n) = 0 := by
  induction n, hjn using Nat.le_induction with
  | base =>
    cases j with
    | zero => omega
    | succ j =>
      rw [siteSign_new, siteSign_old (show i ≤ j by omega)]
      exact pair_spin _
  | succ n h ih =>
    rw [siteSign_old (hij.le.trans h), siteSign_old h]
    exact (pair_extend _ _).trans ih

namespace Chain

variable [Nonempty ι] (C : Chain ι) {ω : ℕ → ℝ}

def siteCorr (i n : ℕ) (ω : ℕ → ℝ) :=
  corr ((C.run n).H (take n ω)) (siteSign ι i n)

def sitePlateau (i n : ℕ) (ω : ℕ → ℝ) :=
  plateau ((C.run n).herm (take n ω)) (siteSign ι i n)

def infiniteCorr (i : ℕ) (ω : ℕ → ℝ) (t : ℝ) :=
  limUnder atTop fun n => C.siteCorr i n ω t

theorem site_overlap (ω : ℕ → ℝ) {i n : ℕ} (h : i ≤ n) :
    tracePair (siteSign ι i n) ((C.run n).H (take n ω)) = ω i := by
  induction n, h using Nat.le_induction with
  | base =>
    cases i with
    | zero => exact pair_first C.H C.start (ω 0)
    | succ i =>
      rw [siteSign_new]
      exact pair_first _ (C.reversing i (take i ω)) (ω (i+1))
  | succ n h ih =>
    rw [siteSign_old h]
    exact (pair_grow _ ((C.run n).H (take n ω)) (C.reversing n (take n ω)) (ω (n+1))).trans ih

theorem site_deficit (ω : ℕ → ℝ) {k i : ℕ} (h : k ≤ i) (n : ℕ) (t : ℝ) :
    1 - C.siteCorr i n ω t ≤ C.wordLoss k ω := by
  let f (x : States Unit n) := bit n x i
  have he : siteSign ι i n = test (f ∘ exterior k n) := by
    have hb : (fun x : States ι n => bit n x i) = f ∘ exterior k n := by
      funext x
      exact ((bit_exterior k n x i).trans (ite_eq_left h)).symm
    exact congrArg test hb
  unfold siteCorr
  rw [he]
  exact (deficit_le_worst ((C.run n).herm _) (test_hermitian _) (test_square _) t).trans
    (C.testLoss_le k n f ω)

theorem site_plateau_lower (ω : ℕ → ℝ) {k i : ℕ} (h : k ≤ i) (n : ℕ) :
    1 - C.sitePlateau i n ω ≤ C.wordLoss k ω :=
  plateau_of_deficit ((C.run n).herm _) (siteSign_hermitian i n) (C.site_deficit ω h n)

theorem site_plateau_pos {i n : ℕ} (hi : ω i ≠ 0) (h : i ≤ n) :
    0 < C.sitePlateau i n ω :=
  plateau_pos_of_energy_overlap ((C.run n).herm _) ((C.site_overlap ω h).trans_ne hi)

theorem site_time_average (i n : ℕ) (ω : ℕ → ℝ) :
    Tendsto (Average.mean (C.siteCorr i n ω)) atTop (𝓝 (C.sitePlateau i n ω)) :=
  meanCorr_tendsto_plateau ((C.run n).herm _) (siteSign_hermitian i n)

theorem site_volume (hi : Summable fun n => C.increment n ω) (i : ℕ) :
    VolumeLimit (fun n => C.siteCorr i n ω) (C.infiniteCorr i ω) := by
  refine volumeLimit_of_dist (m := i) (fun _ => continuous_corr _ _) hi
    (fun n => C.increment_nonneg n ω) (fun n h t => ?_)
  unfold siteCorr
  rw [siteSign_old h]
  exact step_dist ((C.run n).herm _) (siteSign_hermitian i n) (siteSign_square i n)
    (C.reversing n (take n ω)) (ω (n+1)) t

theorem site_inheritance (hi : Summable fun n => C.increment n ω) (i : ℕ)
    {d : ℝ} (hd : 0 ≤ d) (hb : ∀ n ≥ i, d ≤ C.sitePlateau i n ω) :
    d ≤ Average.weight (C.infiniteCorr i ω) ∧
    Tendsto (Average.mean (C.infiniteCorr i ω)) atTop (𝓝 (Average.weight (C.infiniteCorr i ω))) := by
  have h := C.site_volume hi i
  apply Average.time_average h.continuous _ _ hd
  · intro t
    refine le_of_tendsto (h.at_time t).abs (Eventually.of_forall fun n => ?_)
    have he := deficit_mem ((C.run n).herm (take n ω)) (siteSign_hermitian i n)
      (siteSign_square i n) t
    change 1 - C.siteCorr i n ω t ∈ Set.Icc (0:ℝ) 2 at he
    exact abs_le.mpr ⟨by linarith [he.2], by linarith [he.1]⟩
  refine Average.Lower.of_tendsto h.at_time ?_
  filter_upwards [eventually_ge_atTop i] with n hn
  intro w
  exact (mul_le_mul_of_nonneg_right (hb n hn) (sq_nonneg _)).trans
    (Average.lower_plateau ((C.run n).herm _) (siteSign_hermitian i n) w)

end Chain

end Mbl.Sun.Sequence
