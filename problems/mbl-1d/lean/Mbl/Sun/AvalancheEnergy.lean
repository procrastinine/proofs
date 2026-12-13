module

public import Mbl.Sun.AvalancheSpins

/-!
# Energy with the distant longitudinal terms removed

For a spin i in the first block, its projected sign still pairs with
the total energy to give the field at i. Subtracting the fields to the
right of the block keeps the remaining energy bounded as the volume
grows. Each field subtracted costs only its magnitude times the square
root of the memory loss at that site.
-/

@[expose] public section

noncomputable section

namespace Mbl.Sun.Sequence.Chain

open Matrix Mbl.Memory Avalanche Filter
open scoped Matrix.Norms.L2Operator Topology Kronecker

variable {ι : Type} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
private lemma extend_sum (f : ℕ → Matrix ι ι ℂ) (S : Finset ℕ) :
    extend (∑ i ∈ S, f i) = ∑ i ∈ S, extend (f i) := by
  induction S using Finset.induction_on with
  | empty => simp [extend]
  | @insert i S hi ih => rw [Finset.sum_insert hi, extend_add, ih, Finset.sum_insert hi]

omit [DecidableEq ι] in
private lemma pair_sum (P : Matrix ι ι ℂ) (f : ℕ → Matrix ι ι ℂ) (S : Finset ℕ) :
    tracePair P (∑ i ∈ S, f i) = ∑ i ∈ S, tracePair P (f i) := by
  induction S using Finset.induction_on with
  | empty => simp [tracePair]
  | @insert i S hi ih => rw [Finset.sum_insert hi, pair_add, ih, Finset.sum_insert hi]

variable [Nonempty ι] (C : Chain ι)

def longitudinal (ι : Type) [DecidableEq ι] (m n : ℕ) (ω : ℕ → ℝ) :=
  ∑ j ∈ Finset.Ico m n, (ω (j+1) : ℂ) • siteSign ι (j+1) n

omit [Fintype ι] [Nonempty ι] in
private lemma longitudinal_step {m n : ℕ} (h : m ≤ n) (ω : ℕ → ℝ) :
    longitudinal ι m (n+1) ω =
      extend (longitudinal ι m n ω) + (ω (n+1) : ℂ) • spin (States ι n) := by
  unfold longitudinal
  rw [Finset.sum_Ico_succ_top h, siteSign_new, extend_sum]
  refine congrArg (fun a => a + _) (Finset.sum_congr rfl fun j hj => ?_)
  rw [siteSign_old (show j+1 ≤ n from (Finset.mem_Ico.mp hj).2), extend_smul]
  rfl

/-- Keep all interactions but remove the field energy of sites m+1
through n. -/
def stripped (m n : ℕ) (ω : ℕ → ℝ) :=
  (C.run n).H (take n ω) - longitudinal ι m n ω

theorem stripped_norm (ω : ℕ → ℝ) {m n : ℕ} (h : m ≤ n) :
    Real.sqrt (hsSq (C.stripped m n ω)) ≤
      Real.sqrt (hsSq ((C.run m).H (take m ω))) + ∑ j ∈ Finset.Ico m n, C.increment j ω := by
  induction n, h using Nat.le_induction with
  | base => simp [stripped, longitudinal]
  | succ n h ih =>
    have he : C.stripped m (n+1) ω =
        extend (C.stripped m n ω) + C.W n (take n ω) := by
      unfold stripped
      rw [longitudinal_step h, extend_sub]
      change grow ((C.run n).H (take n ω)) (C.W n (take n ω)) (ω (n+1)) - _ = _
      unfold grow
      abel
    rw [he, Finset.sum_Ico_succ_top h, ← add_assoc]
    let A := extend (C.stripped m n ω)
    let W := C.W n (take n ω)
    have ht := hsTriangle (A+W) W 0
    rw [sub_zero, add_sub_cancel_right, sub_zero] at ht
    unfold A at ht
    rw [extend_hsSq] at ht
    exact ht.trans (add_le_add ih le_rfl)

variable {d : ℕ → ℝ} {ω : ℕ → ℝ}

theorem site_energy_bound (hd : ∀ j n t, 1 - C.siteCorr j n ω t ≤ d j)
    {i m n : ℕ} (him : i ≤ m) (hmn : m ≤ n) :
    |ω i| ≤ Real.sqrt (C.sitePlateau i n ω) *
        (Real.sqrt (hsSq ((C.run m).H (take m ω))) +
          ∑ j ∈ Finset.Ico m n, C.increment j ω) +
        ∑ j ∈ Finset.Ico m n, |ω (j+1)| * Real.sqrt (d (j+1)) := by
  let hH := (C.run n).herm (take n ω)
  let P := project hH (siteSign ι i n)
  have he : tracePair P (C.stripped m n ω + longitudinal ι m n ω) = ω i := by
    rw [stripped, sub_add_cancel]
    exact (project_pair hH (Commute.refl _) _).trans (C.site_overlap ω (him.trans hmn))
  rw [← he, pair_add]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (pair_cs P _).trans ?_
    have hp : hsSq P = C.sitePlateau i n ω := project_hs hH _
    rw [hp]
    exact mul_le_mul_of_nonneg_left (C.stripped_norm ω hmn) (Real.sqrt_nonneg _)
  unfold longitudinal
  rw [pair_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj => ?_)
  rw [pair_real, abs_mul]
  have hu := Finset.mem_Ico.mp hj
  exact mul_le_mul_of_nonneg_left
    (project_vs_spin hH (siteSign_hermitian i n) (siteSign_square i n)
      (siteSign_hermitian (j+1) n) (siteSign_square (j+1) n)
      (siteSign_pair (by omega) hu.2) (hd (j+1) n)) (abs_nonneg _)

end Mbl.Sun.Sequence.Chain
