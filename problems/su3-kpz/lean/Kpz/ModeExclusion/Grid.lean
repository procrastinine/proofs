import Kpz.ModeExclusion.Exchange

/-!
# Averages on a grid of disjoint unit blocks

At each fixed time the centered block polynomials on this grid
are orthogonal. Triangular averages of two-time correlations are
therefore uniformly bounded, including the negative square in
the fourth-cumulant formula.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Finset

namespace Kpz.ModeExclusion


open scoped RealInnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {A B : ℝ → H} {U : ℝ → H →ₗᵢ[ℝ] H} {r M : ℝ}

lemma WhiteBlock.pairwise (ha : WhiteBlock A 1 M) {i j : ℕ} (h : i ≠ j) :
    ⟪A i,A j⟫ = 0 := by
  apply ha.disjoint
  rw [le_abs]
  rcases lt_or_gt_of_ne h with h' | h'
  · right
    have : (i:ℝ)+1 ≤ j := by exact_mod_cast (show i+1 ≤ j by omega)
    linarith
  · left
    have : (j:ℝ)+1 ≤ i := by exact_mod_cast (show j+1 ≤ i by omega)
    linarith

lemma orthogonal_sum {ι : Type*} {X : ι → H}
    (h : ∀ i j, i ≠ j → ⟪X i,X j⟫ = 0) (s : Finset ι) :
    ‖∑ i ∈ s, X i‖^2 = ∑ i ∈ s, ‖X i‖^2 := by
  rw [← real_inner_self_eq_norm_sq,sum_inner]
  refine sum_congr rfl fun i hi => ?_
  rw [inner_sum,sum_eq_single_of_mem i hi,real_inner_self_eq_norm_sq]
  exact fun j _ e => h i j e.symm

lemma orthogonal_projection {ι : Type*} {X : ι → H}
    (hM : 0 ≤ M) (h : ∀ i j, i ≠ j → ⟪X i,X j⟫ = 0) (hb : ∀ i, ‖X i‖^2 ≤ M)
    (s : Finset ι) (y : H) : ∑ i ∈ s, ⟪y,X i⟫^2 ≤ ‖y‖^2 * M := by
  let a := fun i => ⟪y,X i⟫
  let Z := ∑ i ∈ s, a i • X i
  let S := ∑ i ∈ s, a i ^ 2
  have he : ⟪y,Z⟫ = S := by simp only [Z,S,inner_sum,real_inner_smul_right,a,sq]
  have hn : ‖Z‖^2 ≤ S * M := by
    unfold Z S
    have ho (i j) (hij : i ≠ j) : ⟪a i • X i,a j • X j⟫ = 0 := by
      rw [real_inner_smul_left,real_inner_smul_right,h i j hij,mul_zero,mul_zero]
    rw [orthogonal_sum ho,sum_mul]
    refine sum_le_sum fun i _ => ?_
    rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
    exact mul_le_mul_of_nonneg_left (hb _) (sq_nonneg _)
  have hu : S^2 ≤ ‖y‖^2 * ‖Z‖^2 := by
    rw [← he,← mul_pow]
    exact sq_le_sq.mpr ((abs_real_inner_le_norm _ _).trans (le_abs_self _))
  by_cases hp : 0 < S
  · apply le_of_mul_le_mul_left _ hp
    change S * S ≤ S * (‖y‖^2 * M)
    nlinarith only [hu,mul_le_mul_of_nonneg_left hn (sq_nonneg ‖y‖)]
  · exact (le_of_not_gt hp).trans (mul_nonneg (sq_nonneg _) hM)

def pulse (A : ℝ → H) (N : ℕ) : H :=
  (Real.sqrt N)⁻¹ • ∑ i ∈ range N, A i

lemma pulse_norm (ha : WhiteBlock A 1 M) (N : ℕ) : ‖pulse A N‖^2 ≤ M := by
  rw [pulse,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,inv_pow,Real.sq_sqrt (by positivity),
    orthogonal_sum (fun i j he => ha.pairwise he)]
  by_cases hn : N = 0
  · simpa [hn] using ha.nonnegative
  have hp : 0 < (N:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  rw [← div_eq_inv_mul,div_le_iff₀ hp]
  simpa [nsmul_eq_mul,mul_comm] using
    (sum_le_sum (s:=range N) (f:=fun i : ℕ => ‖A i‖^2) (g:=fun _ => M) (fun i _ => ha.bound _))

lemma pulse_pair (A B : ℝ → H) (N : ℕ) :
    ⟪pulse A N,pulse B N⟫ =
      (∑ i ∈ range N, ∑ j ∈ range N, ⟪A i,B j⟫) / N := by
  rw [pulse,pulse,real_inner_smul_left,real_inner_smul_right,← mul_assoc,
    ← sq,inv_pow,Real.sq_sqrt (by positivity),sum_inner,div_eq_inv_mul]
  simp only [inner_sum]

def grid (f : ℝ → ℝ) (N : ℕ) : ℝ :=
  (∑ i ∈ range N, ∑ j ∈ range N, f ((i:ℝ)-j)) / N

def squareGrid (A B : ℝ → H) (N : ℕ) : ℝ :=
  (∑ i ∈ range N, ∑ j ∈ range N, ⟪A i,B j⟫^2) / N

lemma squareGrid_nonneg (A B : ℝ → H) (N : ℕ) : 0 ≤ squareGrid A B N := by
  unfold squareGrid
  positivity

lemma squareGrid_bound (ha : WhiteBlock A 1 M) (hb : WhiteBlock B 1 M) (N : ℕ) :
    squareGrid A B N ≤ M^2 := by
  by_cases hn : N = 0
  · simpa [hn,squareGrid] using sq_nonneg M
  unfold squareGrid
  have hp : 0 < (N:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  rw [div_le_iff₀ hp,show M^2 * N = ∑ _i ∈ range N, M^2 by simp [nsmul_eq_mul,mul_comm]]
  refine sum_le_sum fun i _ => ?_
  refine (orthogonal_projection (X:=fun j : ℕ => B j) hb.nonnegative (fun _ _ e => hb.pairwise e)
    (fun _ => hb.bound _) _ (A i)).trans ?_
  rw [sq M]
  exact mul_le_mul_of_nonneg_right (ha.bound _) hb.nonnegative

end Kpz.ModeExclusion
