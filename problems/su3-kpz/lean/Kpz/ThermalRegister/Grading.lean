import Kpz.ThermalRegister.Schur

/-!
# A common norm for blocks that can decrease a grade

Multiply the weight at grade g by tᵍ with t small. Within each
grade the forward and reverse matrices are weighted adjoints.
They need not agree.
Each strict decrease then carries an extra factor t in the column
estimate. Choosing t once for an entire interval allows a loss of
order one over the full product, including every position at which
a grade might change.
-/

noncomputable section

open Finset

namespace Kpz.ThermalRegister

variable {ι : Type*} [Fintype ι] {W M q t : ℝ} {D : ℕ}

/-- The weights have been scaled so that their minimum
is at least one. W bounds their sum and D bounds the grade. -/
structure Grading (ι : Type*) [Fintype ι] (W : ℝ) (D : ℕ) where
  g : ι → ℕ
  w : ι → ℝ
  depth : ∀ i, g i ≤ D
  lower : ∀ i, 1 ≤ w i
  mass : ∑ i, w i ≤ W
  size : 1 ≤ W

namespace Grading

variable (G : Grading ι W D)

def weight (t : ℝ) (i : ι) := t^(G.g i) * G.w i

structure Admissible (p r : ι → ι → ℝ) : Prop where
  nonneg : ∀ i j, 0 ≤ p i j
  row : ∀ i, ∑ j, p i j ≤ 1
  revNonneg : ∀ i j, 0 ≤ r i j
  revRow : ∀ i, ∑ j, r i j ≤ 1
  down : ∀ i j, G.g i < G.g j → p i j = 0
  reversible : ∀ i j, G.g i = G.g j → G.w i * p i j = G.w j * r j i

lemma nonneg (i : ι) : 0 ≤ G.w i := zero_le_one.trans (G.lower i)

lemma pos (ht : 0 < t) (i : ι) : 0 < G.weight t i :=
  mul_pos (pow_pos ht _) (zero_lt_one.trans_le (G.lower _))

lemma weight_lower (ht : 0 < t) (ht' : t ≤ 1) (i : ι) : t^D ≤ G.weight t i :=
  (pow_le_pow_of_le_one ht.le ht' (G.depth i)).trans
    (le_mul_of_one_le_right (pow_nonneg ht.le _) (G.lower i))

lemma weight_mass (ht : 0 < t) (ht' : t ≤ 1) : ∑ i, G.weight t i ≤ W :=
  (Finset.sum_le_sum fun i _ => mul_le_of_le_one_left (G.nonneg i)
    (pow_le_one₀ ht.le ht' (n:=G.g i))).trans G.mass

variable {G} {p r : ι → ι → ℝ} {f : ι → ℝ}

lemma Admissible.entry (h : G.Admissible p r) (i j : ι) : p i j ≤ 1 :=
  (Finset.single_le_sum (f := p i) (fun k _ => h.nonneg i k) (mem_univ j)).trans (h.row i)

lemma Admissible.weighted (h : G.Admissible p r) (ht : 0 < t) (ht' : t ≤ 1)
    (hf : ∀ i, 1 ≤ f i) (hm : ∀ i, f i ≤ M) (i j : ι) :
    G.weight t i * p i j * f i ≤ G.weight t j * r j i * f i +
      G.w i * (t^(G.g j) * t * M) := by
  have hi := G.nonneg i
  have hh := h.revNonneg j i
  have hq := (G.pos ht j).le
  have h₁ := zero_le_one.trans (hf i)
  have h₂ := h₁.trans (hm i)
  rcases lt_trichotomy (G.g i) (G.g j) with he | he | he
  · rw [h.down i j he, mul_zero, zero_mul]
    positivity
  · rw [weight, weight, he, mul_assoc _ (G.w i), h.reversible i j he,
      ← mul_assoc _ (G.w j)]
    exact le_add_of_nonneg_right (by positivity)
  apply le_add_of_nonneg_of_le (by positivity)
  have hg : t^(G.g i) ≤ t^(G.g j) * t := by
    rw [← pow_succ]
    exact pow_le_pow_of_le_one ht.le ht' he
  calc
    _ ≤ G.weight t i * 1 * M := by
      have := G.pos ht i
      gcongr
      · exact h.entry i j
      · exact hm i
    _ = G.w i * (t^(G.g i) * M) := by rw [weight, mul_one]; ring
    _ ≤ _ := by gcongr

lemma Admissible.column (h : G.Admissible p r) (ht : 0 < t) (ht' : t ≤ 1)
    (hf : ∀ i, 1 ≤ f i) (hm : ∀ i, f i ≤ M)
    (hr : ∀ i, ∑ j, r i j * f j ≤ q * f i) (j : ι) :
    ∑ i, G.weight t i * p i j * f i ≤ (q + t * W * M) * (G.weight t j * f j) := by
  refine (Finset.sum_le_sum fun i _ => h.weighted ht ht' hf hm i j).trans ?_
  simp only [Finset.sum_add_distrib, ← mul_assoc, ← Finset.sum_mul]
  have h₁ := zero_le_one.trans (hf j)
  have h₂ := h₁.trans (hm j)
  have hw := zero_le_one.trans G.size
  have hp : ∑ i, G.weight t j * r j i * f i ≤ q * (G.weight t j * f j) := by
    simp only [mul_assoc, ← Finset.mul_sum]
    rw [mul_left_comm q]
    exact mul_le_mul_of_nonneg_left (hr j) (G.pos ht j).le
  rw [mul_assoc (q + t * W * M), add_mul]
  refine add_le_add hp ?_
  calc
    _ ≤ W * t^(G.g j) * t * M := by gcongr; exact G.mass
    _ = t * W * M * (t^(G.g j) * 1 * 1) := by ring
    _ ≤ _ := by
      have := G.nonneg j
      rw [weight]
      gcongr
      · exact G.lower j
      · exact hf j

/-- The only cost of allowing the grade to drop is the additive
term tWM in the one-step norm. -/
theorem Admissible.estimate (h : G.Admissible p r) (ht : 0 < t) (ht' : t ≤ 1)
    (hf : ∀ i, 1 ≤ f i) (hm : ∀ i, f i ≤ M) (hM : 1 ≤ M) (hq : 0 ≤ q)
    (hr : ∀ i, ∑ j, p i j * f j ≤ q * f i)
    (hs : ∀ i, ∑ j, r i j * f j ≤ q * f i) (x : ι → ℝ) :
    energy (G.weight t) (run p x) ≤ (q + t * W * M)^2 * energy (G.weight t) x := by
  have := G.size
  refine schur h.nonneg (fun i => (G.pos ht i).le)
    (fun i => zero_lt_one.trans_le (hf i)) (by positivity) ?_ (h.column ht ht' hf hm hs) x
  intro i
  exact (hr i).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity))
    (zero_le_one.trans (hf i)))

end Grading

end Kpz.ThermalRegister
