module

public import Mbl.Sun.Overlap

/-!
# Removing the energy of distant spins

A lower bound from the energy of the entire system can decay with
system size. In the pairing with an invariant part, the distant
longitudinal terms can instead be controlled by their memory losses.
-/

@[expose] public section

noncomputable section

namespace Mbl.Sun

open Matrix Mbl.Memory
open scoped Matrix.Norms.L2Operator Kronecker

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]

omit [Fintype ι] [DecidableEq ι] [Nonempty ι] in
lemma extend_add (A B : Matrix ι ι ℂ) : extend (A+B) = extend A + extend B := by
  ext i j
  simp [extend, kroneckerMap_apply, add_mul]

omit [Fintype ι] [DecidableEq ι] [Nonempty ι] in
lemma extend_smul (A : Matrix ι ι ℂ) (x : ℝ) :
    extend ((x : ℂ) • A) = (x : ℂ) • extend A := by
  ext i j
  simp [extend, kroneckerMap_apply, mul_assoc]

namespace Sequence.Chain

variable (C : Chain ι)

/-- Contribution of the longitudinal field at step k+1 to the overlap
bound, after subtracting the initial overlap of the two spins. -/
def fieldError (k : ℕ) (ω : ℕ → ℝ) : ℝ :=
  |ω (k+1)| * Real.sqrt (C.tailLoss k ω)

lemma fieldError_nonneg (k : ℕ) (ω : ℕ → ℝ) : 0 ≤ C.fieldError k ω := by
  unfold fieldError
  positivity

theorem block_bound (ω : ℕ → ℝ) {m n : ℕ} (h : m ≤ n) (r : ℝ) :
    ∀ f : Matrix (States ι n) (States ι n) ℂ → ℝ,
    (∀ A B, f (A+B) = f A + f B) →
    (∀ A (t : ℝ), f ((t : ℂ) • A) = t * f A) →
    (∀ A, |f A| ≤ r * Real.sqrt (hsSq A)) →
    (∀ k < n, |f (C.follow k n).Z| ≤ Real.sqrt (C.tailLoss k ω)) →
    |f ((C.run n).H (take n ω))| ≤
      r * (Real.sqrt (hsSq ((C.run m).H (take m ω))) +
        ∑ k ∈ Finset.Ico m n, C.increment k ω) +
        ∑ k ∈ Finset.Ico m n, C.fieldError k ω := by
  induction n, h using Nat.le_induction with
  | base =>
    intro f _ _ hf _
    simpa using hf ((C.run m).H (take m ω))
  | succ n h ih =>
    intro f ha hr hn hl
    let F : Matrix (States ι n × Bool) (States ι n × Bool) ℂ → ℝ := f
    have hf (A B) : F (A + B) = F A + F B := ha A B
    have hfr (A) (t : ℝ) : F ((t : ℂ) • A) = t * F A := hr A t
    have hfn (A) : |F A| ≤ r * Real.sqrt (hsSq A) := hn A
    let g (A : Matrix (States ι n) (States ι n) ℂ) := F (extend A)
    have hg := ih g (by intro A B; unfold g; rw [extend_add, hf])
      (by intro A t; unfold g; rw [extend_smul, hfr])
      (by intro A; unfold g; simpa only [extend_hsSq] using hfn (extend A))
      (by
        intro k hk
        have he := hl k (Nat.lt_succ_of_lt hk)
        rw [C.follow_Z_old hk] at he
        exact he)
    have hs := hl n (Nat.lt_succ_self n)
    rw [C.follow_Z_new] at hs
    let H := (C.run n).H (take n ω)
    let W := C.W n (take n ω)
    change |F (grow H W (ω (n+1)))| ≤ _
    rw [grow, hf, hf, hfr, Finset.sum_Ico_succ_top h, Finset.sum_Ico_succ_top h]
    have hw : |F W| ≤ r * C.increment n ω := hfn W
    have he : |ω (n+1) * F (spin (States ι n))| ≤ C.fieldError n ω := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left hs (abs_nonneg _)
    change |g H + F W + _| ≤ _
    refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans
      (add_le_add hg hw)) he).trans_eq ?_)
    ring

theorem energy_bound (ω : ℕ → ℝ) {m n : ℕ} (h : m ≤ n) :
    |ω 0| ≤ Real.sqrt (C.memory n ω) *
      (Real.sqrt (hsSq ((C.run m).H (take m ω))) +
        ∑ k ∈ Finset.Ico m n, C.increment k ω) +
        ∑ k ∈ Finset.Ico m n, C.fieldError k ω := by
  let hH := (C.run n).herm (take n ω)
  let Z := (C.run n).Z
  let P := project hH Z
  rw [← C.energy_overlap ω n, ← project_pair hH (Commute.refl _)]
  refine C.block_bound ω h _ (tracePair P) (pair_add P) (pair_real P) ?_ ?_
  · intro A
    have hp : hsSq P = C.memory n ω := project_hs hH Z
    exact (pair_cs P A).trans_eq (by rw [hp])
  · intro k hk
    exact project_vs_spin hH (C.run n).sign (C.run n).square (C.follow k n).sign
      (C.follow k n).square (C.later_orthogonal hk) (C.tailLoss_bound hk ω)

end Sequence.Chain

end Mbl.Sun
