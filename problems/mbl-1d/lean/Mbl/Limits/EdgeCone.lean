module

public import Mbl.Limits.EdgeEnergy

/-!
# Finite-volume comparison from the string equations

At site `j`, the derivative of each amplitude depends on just two
amplitudes at distance at most one. Integrating a bound on the difference
between two chains therefore gains a power of time at each step towards
the left edge. Only a common upper bound on the couplings is needed.
-/

@[expose] public section

noncomputable section

namespace Mbl.Limits

open Filter MeasureTheory Finset Mbl.Memory Mbl.Memory.Ising Matrix
open scoped Topology Matrix.Norms.L2Operator

namespace Edge

/-- A uniform bound on the two families of real coefficients. -/
structure Bounded (h J : ℕ → ℝ) (M : ℝ) : Prop where
  field : ∀ j, |h j| ≤ M
  bond : ∀ j, |J j| ≤ M

variable {h J : ℕ → ℝ} {M t : ℝ}

lemma Bounded.nonneg (H : Bounded h J M) : 0 ≤ M :=
  (abs_nonneg _).trans (H.field 0)

lemma Bounded.prev (H : Bounded h J M) (j : ℕ) : |prev J j| ≤ M := by
  unfold Edge.prev
  split
  · simpa using H.nonneg
  · exact H.bond _

/-- Error at depth `d` from a boundary discrepancy of size two. -/
def cone (M : ℝ) (d : ℕ) (t : ℝ) : ℝ := 2 * ((4*M*t)^d / (d.factorial : ℝ))

lemma cone_deriv (M : ℝ) (d : ℕ) (t : ℝ) :
    HasDerivAt (cone M (d+1)) (4 * M * cone M d t) t := by
  have hd := ((((hasDerivAt_id' t).const_mul (4*M)).pow (d+1)).div_const
      ((d+1).factorial : ℝ)).const_mul 2
  change HasDerivAt (fun s => 2 * ((4*M*s)^(d+1) / ((d+1).factorial : ℝ))) _ _
  convert hd using 1
  simp only [cone, Nat.factorial_succ, Nat.cast_mul, Nat.add_sub_cancel]
  have h1 : ((d+1 : ℕ) : ℝ) ≠ 0 := by positivity
  have h2 : (d.factorial : ℝ) ≠ 0 := by positivity
  field_simp

lemma cone_zero (M t : ℝ) : Tendsto (fun d => cone M d t) atTop (𝓝 0) := by
  simpa [cone] using (Real.summable_pow_div_factorial (4*M*t)).tendsto_atTop_zero.const_mul 2

lemma cone_step {d : ℕ} {g g' : ℝ → ℝ} (hg : ∀ s, HasDerivAt g (g' s) s)
    (hc : Continuous g') (h0 : g 0 = 0) (hbound : ∀ s, 0 ≤ s → |g' s| ≤ 4 * M * cone M d s)
    (ht : 0 ≤ t) : |g t| ≤ cone M (d+1) t := by
  have hc' : Continuous (fun s => 4 * M * cone M d s) := by unfold cone; fun_prop
  have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := t)
    (fun s _ => hg s) (hc.intervalIntegrable 0 t)
  have h2 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := t)
    (fun s _ => cone_deriv M d s) (hc'.intervalIntegrable 0 t)
  have h3 := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) (f := g')
    (g := fun s => 4 * M * cone M d s) ht
    (Eventually.of_forall fun s hs => by rw [Real.norm_eq_abs]; exact hbound s hs.1.le)
    (hc'.intervalIntegrable 0 t)
  rw [h1, h2, h0, sub_zero, Real.norm_eq_abs, show cone M (d+1) 0 = 0 by simp [cone],
    sub_zero] at h3
  exact h3

lemma combine {u v a b a' b' E : ℝ} (hu : |u| ≤ M) (hv : |v| ≤ M)
    (ha : |a - a'| ≤ E) (hb : |b - b'| ≤ E) :
    |2 * (u*a - v*b) - 2 * (u*a' - v*b')| ≤ 4 * M * E := by
  rw [show 2 * (u*a - v*b) - 2 * (u*a' - v*b') =
    2 * (u * (a-a') - v * (b-b')) by ring, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)]
  have hm := (abs_nonneg _).trans hu
  calc
    _ ≤ 2 * (|u * (a-a')| + |v * (b-b')|) := by gcongr; exact abs_sub _ _
    _ ≤ 2 * (M*E + M*E) := by rw [abs_mul, abs_mul]; gcongr
    _ = _ := by ring

/-- The pointwise error bound is uniform in the two chain lengths. -/
theorem Motion.compare {n k : ℕ} (p : Motion h J n) (q : Motion h J k)
    (hb : Bounded h J M) {j d : ℕ} (hn : j+d < n) (hk : j+d < k) (ht : 0 ≤ t) :
    |p.a j t - q.a j t| ≤ cone M d t ∧ |p.b j t - q.b j t| ≤ cone M d t := by
  induction d generalizing j t with
  | zero =>
    have he : cone M 0 t = 2 := by simp [cone]
    rw [he]
    constructor
    · exact (abs_sub _ _).trans ((add_le_add (p.a_bound j t) (q.a_bound j t)).trans
        (by norm_num))
    · exact (abs_sub _ _).trans ((add_le_add (p.b_bound j t) (q.b_bound j t)).trans
        (by norm_num))
  | succ d ih =>
    have hjn : j < n := by omega
    have hjk : j < k := by omega
    constructor
    · refine cone_step (g := p.a j - q.a j)
        (g' := fun s =>
          2 * (h j * p.b j s - prev J j * p.b (j-1) s) -
          2 * (h j * q.b j s - prev J j * q.b (j-1) s))
        (fun s => (p.da j hjn s).sub (q.da j hjk s)) ?_ ?_ ?_ ht
      · have hp := p.continuous_b
        have hq := q.continuous_b
        fun_prop
      · simp [p.a_zero j hjn, q.a_zero j hjk]
      · intro s hs
        exact combine (hb.field j) (hb.prev j)
          (ih (j := j) (by omega) (by omega) hs).2
          (ih (j := j-1) (by omega) (by omega) hs).2
    · refine cone_step (g := p.b j - q.b j)
        (g' := fun s =>
          2 * (J j * p.a (j+1) s - h j * p.a j s) -
          2 * (J j * q.a (j+1) s - h j * q.a j s))
        (fun s => (p.db j hjn s).sub (q.db j hjk s)) ?_ ?_ ?_ ht
      · have hp := p.continuous_a
        have hq := q.continuous_a
        fun_prop
      · simp [p.b_zero j hjn, q.b_zero j hjk]
      · intro s hs
        exact combine (hb.bond j) (hb.field j)
          (ih (j := j+1) (by omega) (by omega) hs).1
          (ih (j := j) (by omega) (by omega) hs).1

end Edge

end Mbl.Limits
