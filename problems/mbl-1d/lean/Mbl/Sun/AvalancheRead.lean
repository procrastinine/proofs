module

public import Mbl.Sun.AvalancheBound

/-!
# Finite records in an increasing volume

An infinite word is measured by first fixing the last observed site
and then taking the volume to infinity. The intermediate records are
functions of the exterior word. Adding a spin beyond the last observed
site leaves a fixed record unchanged as a function of the old spins.
-/

@[expose] public section

noncomputable section

namespace Mbl.Sun.Avalanche

open Matrix Mbl.Memory
open scoped Matrix.Norms.L2Operator

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [Fintype κ] [DecidableEq κ]

omit [Fintype κ] [Nonempty ι] in
lemma changed_coarsen {τ : Type*} [DecidableEq τ] (H : Matrix ι ι ℂ) (t : ℝ)
    (u : ι → κ) (v : ι → τ) (h : ∀ i j, v i = v j → u i = u j) :
    changed H u t ≤ changed H v t := by
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ =>
    Finset.sum_le_sum fun j _ => ?_) (by positivity)
  by_cases he : v i = v j
  · simp [he,h i j he]
  rw [ite_eq_right he]
  split
  · exact Complex.normSq_nonneg _
  · exact le_rfl

lemma changed_dist {H : Matrix ι ι ℂ} {W : Matrix (ι × Bool) (ι × Bool) ℂ}
    (hH : H.IsHermitian) (hW : Reverses W) (h t : ℝ) (u : ι → κ) :
    dist (changed H u t) (changed (grow H W h) (fun x => u x.1) t) ≤
      2 * |t| * Real.sqrt (hsSq W) := by
  have hd (f : κ → Bool) :
      |(1 - corr H (test (f ∘ u)) t) -
       (1 - corr (grow H W h) (test (f ∘ (fun x => u x.1))) t)| ≤
      2 * |t| * Real.sqrt (hsSq W) := by
    have he : test (f ∘ (fun x : ι × Bool => u x.1)) = extend (test (f ∘ u)) :=
      (extend_diag (fun i => polarity (f (u i)))).symm
    rw [he, sub_sub_sub_cancel_left, abs_sub_comm, ← Real.dist_eq]
    exact step_dist hH (test_hermitian _) (test_square _) hW h t
  let d : ℝ := Fintype.card (κ → Bool)
  have hp : 0 < d := by unfold d; positivity
  rw [Real.dist_eq]
  apply le_of_mul_le_mul_left _ hp
  rw [← abs_of_pos hp, ← abs_mul, mul_sub]
  unfold d
  rw [← changed_eq hH, ← changed_eq (grow_hermitian hH hW h), ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun f _ => hd f).trans_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, abs_of_pos (show 0 < (Fintype.card (κ → Bool) : ℝ) from hp)]

omit [Nonempty ι] in
lemma continuous_propagator (H : Matrix ι ι ℂ) :
    Continuous (fun t => propagator H t) := by
  let : NormedAlgebra ℚ (Matrix ι ι ℂ) := NormedAlgebra.restrictScalars ℚ ℂ _
  exact NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const)

omit [Nonempty ι] [Fintype κ] in
lemma continuous_changed (H : Matrix ι ι ℂ) (u : ι → κ) :
    Continuous (changed H u) := by
  unfold changed
  refine (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_).div_const _
  by_cases he : u i = u j
  · simp only [ite_eq_left he]
    exact continuous_const
  simp only [ite_eq_right he]
  exact Complex.continuous_normSq.comp ((continuous_propagator H).matrix_elem i j)

omit [Nonempty ι] in
lemma continuous_corr (H Z : Matrix ι ι ℂ) : Continuous (corr H Z) := by
  have he := continuous_propagator H
  exact (Complex.continuous_re.comp
    (((he.mul continuous_const).mul he.star).mul continuous_const).matrix_trace).div_const _

end Mbl.Sun.Avalanche

namespace Mbl.Sun.Sequence

open Matrix Mbl.Memory Avalanche
open scoped Matrix.Norms.L2Operator

variable {ι : Type}

/-- A computational basis word, padded by zero outside the volume. -/
def bit (n : ℕ) : States ι n → ℕ → Bool :=
  Nat.rec (motive := fun i => States ι i → ℕ → Bool)
    (fun (x : ι × Bool) j => if j = 0 then x.2 else false)
    (fun i p (x : States ι i × Bool) j => if j = i+1 then x.2 else p x.1 j) n

lemma bit_step {j n : ℕ} (h : j ≤ n) (x : States ι (n+1)) :
    bit (n+1) x j = bit n x.1 j := by
  change (if j = n+1 then x.2 else bit n x.1 j) = _
  rw [ite_eq_right (by omega : j ≠ n+1)]

lemma bit_exterior (k n : ℕ) (x : States ι n) (j : ℕ) :
    bit n (exterior k n x) j = if k ≤ j then bit n x j else false := by
  induction n with
  | zero =>
    by_cases hj : j = 0
    · subst j
      change (if k = 0 then (x : ι × Bool).2 else false) =
        if k ≤ 0 then x.2 else false
      simp
    change (if j = 0 then _ else false) = if k ≤ j then (if j = 0 then _ else false) else false
    simp [hj]
  | succ n ih =>
    change (if j = n+1 then (if k ≤ n+1 then x.2 else false) else
        bit n (exterior k n x.1) j) = if k ≤ j then
          (if j = n+1 then x.2 else bit n x.1 j) else false
    by_cases hj : j = n+1
    · simp [hj]
    rw [ite_eq_right hj, ite_eq_right hj]
    exact ih x.1

/-- Bits from k through m inclusive, with a fixed value before k. -/
def readout (k m n : ℕ) (x : States ι n) (j : Fin (m+1)) :=
  if k ≤ j.val then bit n x j.val else false

lemma readout_exterior (k m n : ℕ) :
    readout (ι := ι) k m n =
      (fun (x : States Unit n) (j : Fin (m+1)) => bit n x j.val) ∘ exterior k n := by
  funext x j
  exact (bit_exterior _ _ _ _).symm

lemma readout_step {m n : ℕ} (k : ℕ) (h : m ≤ n) :
    readout (ι := ι) k m (n+1) = fun x => readout k m n x.1 := by
  funext x j
  unfold readout
  rw [bit_step (show j.val ≤ n by omega)]

namespace Chain

variable [Fintype ι] [DecidableEq ι] [Nonempty ι] (C : Chain ι)

def finiteChange (k m n : ℕ) (ω : ℕ → ℝ) :=
  changed ((C.run n).H (take n ω)) (readout k m n)

lemma finiteChange_le (k m n : ℕ) (ω : ℕ → ℝ) (t : ℝ) :
    C.finiteChange k m n ω t ≤ C.wordLoss k ω := by
  unfold finiteChange
  rw [readout_exterior]
  exact C.recordChange_le _ _ _ _ _

lemma finiteChange_mono (k n : ℕ) (ω : ℕ → ℝ) (t : ℝ) :
    Monotone (fun m => C.finiteChange k m n ω t) := by
  intro m l h
  apply changed_coarsen
  intro x y he
  funext i
  exact congrFun he ⟨i.val, by omega⟩

lemma finiteChange_dist (k : ℕ) {m n : ℕ} (h : m ≤ n) (ω : ℕ → ℝ) (t : ℝ) :
    dist (C.finiteChange k m n ω t) (C.finiteChange k m (n+1) ω t) ≤
      2 * |t| * C.increment n ω := by
  unfold finiteChange
  rw [readout_step k h]
  exact changed_dist ((C.run n).herm _) (C.reversing n _) (ω (n+1)) t (readout k m n)

end Chain

end Mbl.Sun.Sequence
