module

public import Mbl.Retention.Fourth

/-!
# Retention for product site marginals

A site is specified by a block index and a position within the block.
The two random fields on this array need not be independent of one another.
For the correlation bound, positivity is needed only for the differences
of two sites. This allows the correlations between distinct sites to
depend on which site is measured first.
-/

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Finset

namespace Mbl.Retention

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {k n : ℕ} {M D : ℝ} {Z Z' : Fin k × Fin n → Ω → ℝ}

/-- Each marginal is a product of centered unit-variance charges. -/
structure SiteLaw (μ : Measure Ω) (Z : Fin k × Fin n → Ω → ℝ) : Prop where
  measurable : ∀ i, Measurable (Z i)
  fourth : ∀ i, MemLp (Z i) 4 μ
  centered : ∀ i, ∫ ω, Z i ω ∂μ = 0
  second : ∀ i, ∫ ω, (Z i ω)^2 ∂μ = 1
  independent : iIndepFun Z μ

/-- The total standardized charge in block j. -/
def total (Z : Fin k × Fin n → Ω → ℝ) (j : Fin k) (ω : Ω) := ∑ i, Z (j,i) ω

lemma SiteLaw.moments (h : SiteLaw μ Z) (j : Fin k) :
    (∫ ω, (total Z j ω)^2 ∂μ) = n ∧
    (∫ ω, (total Z j ω)^4 ∂μ)
      = (∑ i, ∫ ω, (Z (j,i) ω)^4 ∂μ) + 3*n*((n : ℝ)-1) := by
  have hinj : Function.Injective (fun i : Fin n => (j,i)) :=
    fun _ _ he => congrArg Prod.snd he
  simpa only [total, card_univ, Fintype.card_fin] using
    sum_moments (h.independent.precomp hinj) (fun _ => h.measurable _)
      (fun _ => h.fourth _) (fun _ => h.centered _) (fun _ => h.second _) univ

omit [IsProbabilityMeasure μ] in
lemma SiteLaw.total_fourth (h : SiteLaw μ Z) (j : Fin k) : MemLp (total Z j) 4 μ :=
  memLp_finsetSum univ fun i _ => h.fourth (j,i)

lemma SiteLaw.block_law (h : SiteLaw μ Z) : BlockLaw μ n (total Z) := by
  refine ⟨fun j => (h.total_fourth j).mono_exponent (by norm_num), ?_,
    fun j => (h.moments j).1, ?_⟩
  · intro j
    unfold total
    rw [integral_finsetSum univ (fun i _ => (h.fourth (j,i)).integrable (by norm_num))]
    simp [h.centered]
  · intro i j hij
    let row (a : Fin k) := ({a} : Finset (Fin k)) ×ˢ (univ : Finset (Fin n))
    have hd : Disjoint (row i) (row j) := by
      rw [Finset.disjoint_left]
      rintro ⟨a,b⟩ ha hb
      simp [row] at ha hb
      exact hij (ha.trans hb.symm)
    let sumRow (a : Fin k) (v : row a → ℝ) :=
      ∑ b : Fin n, v ⟨(a,b), by simp [row]⟩
    have hm (a : Fin k) : Measurable (sumRow a) :=
      Finset.measurable_sum univ fun b _ => measurable_pi_apply _
    exact (h.independent.indepFun_finset (row i) (row j) hd h.measurable).comp (hm i) (hm j)

lemma SiteLaw.fourth_bound (h : SiteLaw μ Z) (hD2 : 2 ≤ D^2)
    (h4 : ∀ i, ∫ ω, (Z i ω)^4 ∂μ ≤ 1 + D^2) (j : Fin k) :
    ∫ ω, (total Z j ω)^4 ∂μ ≤ (1+D^2)*(n : ℝ)^2 := by
  rw [(h.moments j).2]
  have hh := sum_le_sum (s := univ) (fun i _ => h4 (j,i))
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hh
  have hn : 0 ≤ (n : ℝ) * ((n : ℝ)-1) := by
    cases n
    · norm_num
    · simp only [Nat.cast_succ, add_sub_cancel_right]
      positivity
  linarith only [hh, mul_nonneg (sub_nonneg.mpr hD2) hn]

omit [IsProbabilityMeasure μ] in
/-- Only the symmetrized off-diagonal correlations need an upper bound.
For these it suffices that a difference of two charges has nonnegative
autocorrelation and that the single-site autocorrelations are at most M. -/
lemma total_correlation {F G : Fin n → Ω → ℝ}
    (hf : ∀ i, MemLp (F i) 2 μ) (hg : ∀ i, MemLp (G i) 2 μ)
    (hm : ∀ i, ∫ ω, F i ω * G i ω ∂μ ≤ M)
    (hd : ∀ i j, 0 ≤ ∫ ω, (F i ω - F j ω) * (G i ω - G j ω) ∂μ) :
    ∫ ω, (∑ i, F i ω) * (∑ i, G i ω) ∂μ ≤ (n : ℝ)^2*M := by
  let C (i j : Fin n) := ∫ ω, F i ω * G j ω ∂μ
  have hi (i j : Fin n) : Integrable (fun ω => F i ω * G j ω) μ :=
    (hf i).integrable_mul (hg j)
  have hs (i j : Fin n) : C i j + C j i ≤ 2*M := by
    have he (ω : Ω) : (F i ω - F j ω) * (G i ω - G j ω) =
        (F i ω * G i ω + F j ω * G j ω) - (F i ω * G j ω + F j ω * G i ω) := by ring
    have ha (a b c d : Fin n) :
        Integrable (fun ω => F a ω * G b ω + F c ω * G d ω) μ := (hi a b).add (hi c d)
    have hh := hd i j
    simp_rw [he] at hh
    rw [integral_sub (ha i i j j) (ha i j j i),
      integral_add (hi i i) (hi j j), integral_add (hi i j) (hi j i)] at hh
    unfold C
    linarith [hm i, hm j]
  have hs' : (∑ i, ∑ j, (C i j + C j i)) ≤ ∑ _ : Fin n, ∑ _ : Fin n, 2*M :=
    sum_le_sum fun i _ => sum_le_sum fun j _ => hs i j
  simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hs'
  rw [sum_comm (f := fun i j => C j i)] at hs'
  have hrow (i : Fin n) : Integrable (fun ω => ∑ j, F i ω * G j ω) μ :=
    integrable_finsetSum univ fun j _ => hi i j
  simp_rw [sum_mul_sum]
  rw [integral_finsetSum univ (fun i _ => hrow i)]
  simp_rw [integral_finsetSum univ (fun j _ => hi _ j)]
  unfold C at hs'
  linarith only [hs']

variable {R K B : ℝ} {X : Fin (k+1) → Ω → ℝ} {p : ℝ → ℝ}

/-- The probability estimate from two product marginals. The fourth-moment
constant D can be chosen as √2 for a standardized two-valued spin with
equal probabilities. The transfers themselves need no moment bounds. -/
theorem bound_of_site_laws
    (hk : 0 < k) (hn : 0 < n) (hD : 0 ≤ D) (hD2 : 2 ≤ D^2) (hB : 1 ≤ B)
    (hRK : max 1 R ≤ K) (hK : K ≤ R + 2*B*√(n : ℝ))
    (hX : ∀ i, Measurable (X i))
    (hstationary : ∀ i r, μ.real {ω | |X i ω| ≤ r} = p r)
    (hflow : ∀ᵐ ω ∂μ, ∀ j : Fin k,
      total Z' j ω - total Z j ω = X j.succ ω - X j.castSucc ω)
    (hz : SiteLaw μ Z) (hz' : SiteLaw μ Z')
    (h4 : ∀ i, ∫ ω, (Z i ω)^4 ∂μ ≤ 1 + D^2)
    (hm : ∀ i, ∫ ω, Z i ω * Z' i ω ∂μ ≤ M)
    (hd : ∀ i j, 0 ≤ ∫ ω, (Z i ω - Z j ω) * (Z' i ω - Z' j ω) ∂μ) :
    p R ≤ (1 + n*M) / 2 + D / √(k : ℝ) + 2*K / √(n : ℝ)
      + k * (p (R + 2*B*√(n : ℝ)) - p K + k / B^2) := by
  refine bound_of_block_laws hk hn hD hB hRK hK hX hstationary hflow hz.block_law
    hz'.block_law (fun j => power_integrable (hz.total_fourth j) le_rfl)
    (hz.fourth_bound hD2 h4) ?_
  intro j
  exact total_correlation (F := fun i => Z (j,i)) (G := fun i => Z' (j,i))
    (fun i => (hz.fourth (j,i)).mono_exponent (by norm_num))
    (fun i => (hz'.fourth (j,i)).mono_exponent (by norm_num))
    (fun i => hm (j,i)) (fun i l => hd (j,i) (j,l))

end Mbl.Retention
