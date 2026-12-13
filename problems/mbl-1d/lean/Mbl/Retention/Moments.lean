module

public import Mbl.Retention.Measurements
public import Mathlib.Probability.Independence.Integration

/-!
# Block marginals of the two measurements

Independence is used within each measurement, never between the two.
For disjoint blocks it gives the variance of the initial square sum.
Applied to each prefix it also bounds the change in the transfer from
one cut to another without any moment assumption on a single transfer.
-/

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Finset

namespace Mbl.Retention

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {k n : ℕ} {Y Y' : Fin k → Ω → ℝ} {D : ℝ}

/-- The marginal law of k disjoint blocks of n standardized sites. -/
structure BlockLaw (μ : Measure Ω) (n : ℕ) (Y : Fin k → Ω → ℝ) : Prop where
  square : ∀ j, MemLp (Y j) 2 μ
  centered : ∀ j, ∫ ω, Y j ω ∂μ = 0
  second : ∀ j, ∫ ω, (Y j ω)^2 ∂μ = n
  independent : Pairwise fun i j => IndepFun (Y i) (Y j) μ

/-- Only pairwise independence is needed for the second moment. -/
lemma centered_sum_square {V : ℝ} (hy : ∀ j, MemLp (Y j) 2 μ)
    (h0 : ∀ j, ∫ ω, Y j ω ∂μ = 0)
    (hi : Pairwise fun i j => IndepFun (Y i) (Y j) μ)
    (hv : ∀ j, ∫ ω, (Y j ω)^2 ∂μ ≤ V) :
    ∫ ω, (∑ j, Y j ω)^2 ∂μ ≤ k*V := by
  have hmul (i j : Fin k) : Integrable (fun ω => Y i ω * Y j ω) μ :=
    (hy i).integrable_mul (hy j)
  have hrow (i : Fin k) : Integrable (fun ω => ∑ j, Y i ω * Y j ω) μ :=
    integrable_finsetSum univ fun j _ => hmul i j
  simp_rw [sq, sum_mul_sum]
  rw [integral_finsetSum univ (fun i _ => hrow i)]
  calc
    _ ≤ ∑ _ : Fin k, V := by
      refine sum_le_sum fun i _ => ?_
      rw [integral_finsetSum univ (fun j _ => hmul i j), sum_eq_single_of_mem i (mem_univ i)]
      · simpa only [sq] using hv i
      · intro j _ hji
        have h := (hi hji.symm).integral_mul_eq_mul_integral
          (hy i).aestronglyMeasurable (hy j).aestronglyMeasurable
        simpa only [Pi.mul_apply, h0, zero_mul] using h
    _ = k*V := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

private lemma telescope (U : Fin (k+1) → ℝ) (j : Fin k) :
    (∑ i : Fin (j.val+1), (U (Fin.castLE j.isLt i).succ -
      U (Fin.castLE j.isLt i).castSucc)) = U j.succ - U 0 := by
  let f (i : Fin (j.val+1+1)) := U (Fin.castLE (Nat.succ_le_succ j.isLt) i)
  have he := (Fin.sum_univ_succ f).symm.trans (Fin.sum_univ_castSucc f)
  rw [sum_sub_distrib]
  change (∑ i : Fin (j.val+1), f i.succ) - (∑ i : Fin (j.val+1), f i.castSucc) = f (Fin.last (j.val+1)) - f 0
  linarith

private def initial (j : Fin k) (Y : Fin k → Ω → ℝ) (ω : Ω) :=
  ∑ i : Fin (j.val+1), Y (Fin.castLE j.isLt i) ω

private lemma initial_square (h : BlockLaw μ n Y) (j : Fin k) :
    MemLp (initial j Y) 2 μ ∧ ∫ ω, (initial j Y ω)^2 ∂μ ≤ (k : ℝ)*n := by
  refine ⟨memLp_finsetSum univ (fun i _ => h.square (Fin.castLE j.isLt i)), ?_⟩
  refine (centered_sum_square (Y := fun i => Y (Fin.castLE j.isLt i))
    (fun _ => h.square _) (fun _ => h.centered _) ?_ (fun _ => (h.second _).le)).trans ?_
  · exact fun _ _ hne => h.independent ((Fin.castLE_injective j.isLt).ne hne)
  · exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr j.isLt) (Nat.cast_nonneg n)

/-- Prefix telescoping and the two product marginals control a difference
of transfers, even if the transfers have no finite second moment. -/
theorem change_square {X : Fin (k+1) → Ω → ℝ}
    (h : BlockLaw μ n Y) (h' : BlockLaw μ n Y')
    (hflow : ∀ᵐ ω ∂μ, ∀ j : Fin k, Y' j ω - Y j ω = X j.succ ω - X j.castSucc ω)
    (j : Fin k) :
    Integrable (fun ω => (X j.succ ω - X 0 ω)^2) μ ∧
      ∫ ω, (X j.succ ω - X 0 ω)^2 ∂μ ≤ 4*k*n := by
  have he : (fun ω => (initial j Y' ω - initial j Y ω)^2) =ᵐ[μ]
      (fun ω => (X j.succ ω - X 0 ω)^2) := by
    filter_upwards [hflow] with ω hω
    unfold initial
    rw [← sum_sub_distrib, ← telescope (fun i => X i ω) j]
    simp only [hω]
  obtain ⟨hi,hb⟩ := initial_square h j
  obtain ⟨hi',hb'⟩ := initial_square h' j
  have hd : Integrable (fun ω => (initial j Y' ω - initial j Y ω)^2) μ :=
    (hi'.sub hi).integrable_sq
  refine ⟨hd.congr he, ?_⟩
  rw [← integral_congr_ae he]
  have hh : (∫ ω, (initial j Y' ω - initial j Y ω)^2 ∂μ) ≤
      ∫ ω, 2 * (initial j Y' ω)^2 + 2 * (initial j Y ω)^2 ∂μ := by
    apply integral_mono hd ((hi'.integrable_sq.const_mul 2).add (hi.integrable_sq.const_mul 2))
    intro ω
    simp only [Pi.add_apply]
    nlinarith [sq_nonneg (initial j Y' ω + initial j Y ω)]
  rw [integral_add (hi'.integrable_sq.const_mul 2) (hi.integrable_sq.const_mul 2),
    integral_const_mul, integral_const_mul] at hh
  linarith

variable [IsProbabilityMeasure μ]

/-- A fourth moment bound yields concentration of the sum of the
initial squares on k independent blocks. -/
theorem fluctuation_square (h : BlockLaw μ n Y)
    (h4i : ∀ j, Integrable (fun ω => (Y j ω)^4) μ)
    (h4 : ∀ j, ∫ ω, (Y j ω)^4 ∂μ ≤ (1+D^2)*(n : ℝ)^2) :
    Integrable (fun ω => (fluctuation n Y ω)^2) μ ∧
      ∫ ω, (fluctuation n Y ω)^2 ∂μ ≤ D^2*k*(n : ℝ)^2 := by
  let F (j : Fin k) (ω : Ω) := (Y j ω)^2 - n
  have hF (j : Fin k) : MemLp (F j) 2 μ := by
    have hs : MemLp (fun ω => (Y j ω)^2) 2 μ := by
      apply (memLp_two_iff_integrable_sq (h.square j).integrable_sq.aestronglyMeasurable).mpr
      simpa only [← pow_mul] using h4i j
    exact hs.sub (memLp_const (n : ℝ))
  have h0 (j : Fin k) : ∫ ω, F j ω ∂μ = 0 := by
    unfold F
    rw [integral_sub (h.square j).integrable_sq (integrable_const _), h.second]
    simp
  have hi : Pairwise fun i j => IndepFun (F i) (F j) μ := by
    have hm : Measurable (fun x : ℝ => x^2 - n) :=
      (measurable_id'.pow_const 2).sub measurable_const
    exact fun _ _ hne => (h.independent hne).comp hm hm
  have hv (j : Fin k) : ∫ ω, (F j ω)^2 ∂μ ≤ D^2*(n : ℝ)^2 := by
    have hep (ω : Ω) : (F j ω)^2 =
        (Y j ω)^4 - (2*n)*(Y j ω)^2 + (n : ℝ)^2 := by unfold F; ring
    have hs := (h.square j).integrable_sq.const_mul (2*n)
    have hdiff : Integrable (fun ω => (Y j ω)^4 - (2*n)*(Y j ω)^2) μ := (h4i j).sub hs
    simp_rw [hep]
    rw [integral_add hdiff (integrable_const _), integral_sub (h4i j) hs,
      integral_const_mul, h.second, integral_const, probReal_univ, one_smul]
    linarith [h4 j]
  refine ⟨(memLp_finsetSum univ (fun j _ => hF j)).integrable_sq, ?_⟩
  exact (centered_sum_square hF h0 hi hv).trans_eq (by ring)

variable {M R K B : ℝ} {X : Fin (k+1) → Ω → ℝ} {p : ℝ → ℝ}

/-- Quantitative linear memory from a joint law with product block marginals. -/
theorem bound_of_block_laws
    (hk : 0 < k) (hn : 0 < n) (hD : 0 ≤ D) (hB : 1 ≤ B)
    (hRK : max 1 R ≤ K) (hK : K ≤ R + 2*B*√(n : ℝ))
    (hX : ∀ i, Measurable (X i))
    (hstationary : ∀ i r, μ.real {ω | |X i ω| ≤ r} = p r)
    (hflow : ∀ᵐ ω ∂μ, ∀ j : Fin k, Y' j ω - Y j ω = X j.succ ω - X j.castSucc ω)
    (hy : BlockLaw μ n Y) (hz : BlockLaw μ n Y')
    (h4i : ∀ j, Integrable (fun ω => (Y j ω)^4) μ)
    (h4 : ∀ j, ∫ ω, (Y j ω)^4 ∂μ ≤ (1+D^2)*(n : ℝ)^2)
    (hc : ∀ j, ∫ ω, Y j ω * Y' j ω ∂μ ≤ (n : ℝ)^2*M) :
    p R ≤ (1 + n*M) / 2 + D / √(k : ℝ) + 2*K / √(n : ℝ)
      + k * (p (R + 2*B*√(n : ℝ)) - p K + k / B^2) := by
  obtain ⟨hi,hv⟩ := fluctuation_square hy h4i h4
  exact bound hk hn hD hB hRK hK hX hstationary hflow hy.square hz.square
    hy.second hz.second hc hi hv (fun j => (change_square hy hz hflow j).1)
    (fun j => (change_square hy hz hflow j).2)

end Mbl.Retention
