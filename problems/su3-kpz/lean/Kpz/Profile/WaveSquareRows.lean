module

public import Kpz.Profile.WaveSquareAngles
public import Mathlib.Data.Nat.Dist

/-!
# The row sums of the block Gram matrix

For each block the norm estimates decay as the inverse square root
of its distance from the diagonal. The sum over an interval is bounded
by a telescoping difference of square roots.
-/

@[expose] public section

noncomputable section

open MeasureTheory

namespace Kpz.Profile.UniformColour.Certificate.Square

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {m k p : ℕ} {w A : ℝ} {g : Ω → ℝ}

omit [IsProbabilityMeasure μ] in
theorem RankScale.supremum (s : RankScale m k w) (hp : k ≤ p)
    {f : Fin m → Ω → ℝ} (ha : 0 ≤ A) (h : ∀ i, Control μ p (f i) A) :
    Control μ p (fun x => ⨆ i, f i x) (1.001*A) := by
  have : Nonempty (Fin m) := ⟨⟨0,s.blocks⟩⟩
  refine s.maximum hp (by simp) ha h
    (AEMeasurable.iSup (f:=f) (fun i => (h i).finite.aestronglyMeasurable.aemeasurable)).aestronglyMeasurable ?_
  filter_upwards with x
  obtain ⟨i,hi⟩ := exists_eq_ciSup_of_finite (f:=fun i => f i x)
  exact ⟨i,by rw [hi]⟩

private def rowWeight (i j : ℕ) : ℝ :=
  if i=j then 1 else 5/√(Nat.dist i j:ℝ)

private def primitive (i j : ℕ) : ℝ :=
  10*(√((j-i-1:ℕ):ℝ)-√((i-j:ℕ):ℝ)) + if i<j then 1 else 0

private lemma step {n : ℕ} (hn : 0 < n) :
    5/√(n:ℝ) ≤ 10*(√(n:ℝ)-√((n-1:ℕ):ℝ)) := by
  have hp : 0 < (n:ℝ) := by positivity
  rw [div_le_iff₀ (by positivity)]
  have h1 := Real.sq_sqrt hp.le
  have h2 := Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) (n-1))
  rw [Nat.cast_sub (by omega),Nat.cast_one] at h2 ⊢
  linarith only [h1,h2,sq_nonneg (√(n:ℝ)-√((n:ℝ)-1))]

private lemma row_step (i j : ℕ) :
    rowWeight i j ≤ primitive i (j+1) - primitive i j := by
  unfold rowWeight primitive
  rcases lt_trichotomy i j with h|h|h
  · rw [ite_eq_right h.ne,ite_eq_left (by omega),ite_eq_left h,Nat.dist_eq_sub_of_le h.le,
      show i-(j+1) = 0 by omega,show i-j = 0 by omega,show j+1-i-1 = j-i by omega]
    simpa only [Nat.cast_zero,Real.sqrt_zero,sub_zero,add_sub_add_right_eq_sub,
      ← mul_sub] using step (show 0 < j-i by omega)
  · subst j
    simp
  rw [ite_eq_right h.ne',ite_eq_right (by omega),ite_eq_right (by omega),Nat.dist_eq_sub_of_le_right h.le,
    show j+1-i-1 = 0 by omega,show j-i-1 = 0 by omega,show i-(j+1) = i-j-1 by omega]
  simp only [Nat.cast_zero,Real.sqrt_zero]
  linarith only [step (show 0 < i-j by omega)]

private lemma row_total (i : Fin m) :
    ∑ j : Fin m, rowWeight i j ≤ 21*√(m:ℝ) := by
  rw [Fin.sum_univ_eq_sum_range (rowWeight i)]
  apply le_trans (Finset.sum_le_sum (s:=Finset.range m) fun j _ => row_step i j)
  rw [Finset.sum_range_sub]
  unfold primitive
  rw [ite_eq_left i.isLt,ite_eq_right (by omega),show i.val-m = 0 by omega]
  simp only [Nat.zero_sub,Nat.sub_zero,Nat.cast_zero,Real.sqrt_zero]
  have h₁ := Real.sqrt_le_sqrt (show ((m-i.val-1:ℕ):ℝ) ≤ m by
    exact_mod_cast (show m-i.val-1 ≤ m by omega))
  have h₂ := Real.sqrt_le_sqrt (show (i.val:ℝ) ≤ m by exact_mod_cast i.isLt.le)
  have h₃ : 1 ≤ √(m:ℝ) := by
    rw [Real.le_sqrt (by norm_num) (by positivity),one_pow]
    exact_mod_cast (show 1 ≤ m from Nat.zero_lt_of_lt i.isLt)
  linarith

/-- Neighbouring blocks use the isometric bound. At larger separations
we use a projection test inside their common ambient subspace. -/
def PairTest (μ : Measure Ω) (w : ℝ) (i j : ℕ) (g : Ω → ℝ) : Prop :=
  if Nat.dist i j ≤ 1 then UnitBound μ g
  else Forward μ g (2.01*w) (2.01*w) (0.99*Nat.dist i j*w)

private theorem pair (s : RankScale m k w) {i j : ℕ} (h : PairTest μ w i j g) :
    Control μ (8*k) g (rowWeight i j) := by
  unfold PairTest at h
  have hp := s.pos
  unfold rowWeight
  by_cases he : i=j
  · subst j
    simp at h ⊢
    exact h.control (by omega) le_rfl
  rw [ite_eq_right he]
  split at h
  · have hd : Nat.dist i j = 1 := by unfold Nat.dist at *; omega
    apply h.control (by omega)
    norm_num [hd]
  have : 0 < Nat.dist i j := by omega
  exact (forward_pair s (by positivity) h).restrict (by omega)

theorem row_maximum (s : RankScale m k w) {f : Fin m → Fin m → Ω → ℝ}
    (h : ∀ i j : Fin m, PairTest μ w i j (f i j)) :
    Control μ (8*k) (fun x => ⨆ i, ∑ j, f i j x) (22*√(m:ℝ)) := by
  have hr (i : Fin m) : Control μ (8*k) (fun x => ∑ j, f i j x) (21*√(m:ℝ)) :=
    (Control.sum (C:=fun j : Fin m => rowWeight i j)
      (by have := s.pos; omega) (fun j _ => pair s (h i j))).relax (row_total i)
  exact (s.supremum (by omega) (by positivity) hr).relax
    (by linarith only [Real.sqrt_nonneg (m:ℝ)])

end Kpz.Profile.UniformColour.Certificate.Square

