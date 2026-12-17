import Kpz.ThermalState.BlockMoment

/-!
# Site products in an interval decomposition

A word specifies one matrix per site, with an initial margin of
identity factors. Cutting the word splits it into two padded products.
If its nonidentity factors end in a fixed window, the norms of every
prefix and every translated suffix are uniformly bounded.
-/

noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Interval
namespace Kpz.ThermalState.Block
open Kpz.Lax Kpz.LaxFamily Kpz.Setting Kpz.Yangian Finset
open Kpz.CurrentBound
variable {d n : ℕ} [NeZero d]

open Kpz.Rows Kpz.Experiment

/-- A one-sided list of site matrices. -/
abbrev Word (d : ℕ) := ℕ → One d

/-- All the sites starting at `n` are identity factors. -/
def Stops (x : Word d) (n : ℕ) := ∀ i, n ≤ i → x i = 1

/-- Delete the first `j` site matrices. -/
def skip (x : Word d) (j : ℕ) : Word d := fun i => x (j+i)

/-- Tensor product on `m` sites, with `l` initial identity factors. -/
def word (x : Word d) (l m : ℕ) : Obs d m :=
  tpv fun i => if i.val < l then 1 else x (i.val-l)

variable {m l k : ℕ} {x : Word d}

omit [NeZero d] in
theorem skip_zero (x : Word d) : skip x 0 = x := by funext i; simp [skip]

omit [NeZero d] in
theorem Stops.skip (hx : Stops x n) (j : ℕ) : Stops (Block.skip x j) (n-j) :=
  fun i hi => hx _ (by omega)

omit [NeZero d] in
theorem Stops.mono (hx : Stops x n) (hk : n ≤ k) : Stops x k :=
  fun i hi => hx i (hk.trans hi)

omit [NeZero d] in
theorem word_one (x : Word d) (h : m ≤ l) : word x l m = 1 := by
  unfold word
  simp only [show ∀ i : Fin m, i.val < l from fun i => by omega, ite_true, tpv_one]

omit [NeZero d] in
theorem Stops.identity (hx : Stops x 0) (l m : ℕ) : word x l m = 1 := by
  simp only [word, fun i => hx i (Nat.zero_le _), ite_self, tpv_one]

theorem word_split (x : Word d) (l : ℕ) (h : k+m = n) :
    word x l n =
      padL d 0 n 0 k (word x l k) *
        padL d 0 n k m (word (skip x (k-l)) (l-k) m) := by
  rw [word, word, word, padL_apply, toMat_emb_tpv (by omega), padL_apply,
    toMat_emb_tpv (by omega), tpv_mul]
  congr 1
  funext i
  by_cases hi : i.val < k
  · rw [padF, padF, dite_eq_left (by omega), dite_eq_right (by omega), Matrix.mul_one]
    simp
  · rw [padF, padF, dite_eq_right (by omega), dite_eq_left (by omega), Matrix.one_mul]
    simp only [skip]
    split_ifs with h₁ h₂ h₂
    · rfl
    · omega
    · omega
    · congr 1; omega

theorem word_pad (hx : Stops x n) (h : l+n ≤ m) :
    padL d 0 m l n (word x 0 n) = word x l m := by
  rw [word, word, padL_apply, toMat_emb_tpv h]
  congr 1
  funext i
  by_cases hi : i.val < l
  · rw [padF, dite_eq_right (by omega), ite_eq_left hi]
  · rw [padF, ite_eq_right hi]
    split
    · simp
    · exact (hx (i.val-l) (by omega)).symm

theorem word_prefix (hx : Stops x n) (l j : ℕ) :
    padL d 0 (l+j+1) l (min n (j+1)) (word x 0 (min n (j+1))) =
      word x l (l+j+1) := by
  rw [word, word, padL_apply, toMat_emb_tpv (by omega)]
  congr 1
  funext i
  by_cases hi : i.val < l
  · rw [padF, dite_eq_right (by omega), ite_eq_left hi]
  · rw [padF, ite_eq_right hi]
    split
    · simp
    · exact (hx (i.val-l) (by omega)).symm

/-- A finite bound covering all initial substrings. -/
def wordBound (x : Word d) (n : ℕ) := ∑ j ∈ range (n+1), ‖word x 0 j‖

omit [NeZero d] in
theorem wordBound_nonneg (x : Word d) (n : ℕ) : 0 ≤ wordBound x n :=
  sum_nonneg fun _ _ => norm_nonneg _

theorem norm_word (hx : Stops x n) (l j : ℕ) : ‖word x l (l+j+1)‖ ≤ wordBound x n := by
  rw [← word_prefix hx l j]
  refine (norm_padL_le (by omega) 0 _).trans ?_
  exact single_le_sum (f := fun k => ‖word x 0 k‖) (fun k _ => norm_nonneg _)
    (mem_range.mpr (by omega : min n (j+1) < n+1))

/-- A finite bound covering every substring of a fixed word. -/
def substringBound (x : Word d) (n : ℕ) := 1 + ∑ j ∈ range n, wordBound (skip x j) n

omit [NeZero d] in
theorem one_le_substringBound (x : Word d) (n : ℕ) : 1 ≤ substringBound x n :=
  le_add_of_nonneg_right (sum_nonneg fun _ _ => wordBound_nonneg _ _)

theorem norm_substring (hx : Stops x n) (j k : ℕ) :
    ‖word (skip x j) 0 k‖ ≤ substringBound x n := by
  by_cases hj : j < n
  · cases k with
    | zero =>
      rw [word_one _ le_rfl, norm_one]
      exact one_le_substringBound _ _
    | succ k =>
      have ht := norm_word ((hx.skip j).mono (by omega : n-j ≤ n)) 0 k
      rw [zero_add] at ht
      exact ht.trans (le_add_of_nonneg_of_le zero_le_one
        (single_le_sum (f := fun a => wordBound (skip x a) n)
          (fun a _ => wordBound_nonneg _ _) (mem_range.mpr hj)))
  · have h : Stops (skip x j) 0 := by simpa only [Nat.sub_eq_zero_of_le (le_of_not_gt hj)] using hx.skip j
    rw [h.identity, norm_one]
    exact one_le_substringBound _ _

end Kpz.ThermalState.Block
