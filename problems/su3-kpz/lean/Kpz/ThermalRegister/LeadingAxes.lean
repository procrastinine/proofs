import Kpz.ThermalRegister.AxisBound

/-!
# A grading from root coordinates of the dual tensor product

The leading coefficients need no bounds on the number of summands.
A fixed number of coordinates controls both their order of vanishing
and a polynomial bound uniform in the width.
-/

noncomputable section
set_option linter.unusedSectionVars false

open Matrix Finset Kpz.LaxFamily Kpz.Yangian
open scoped Kronecker

namespace Kpz.ThermalRegister

variable {N : ℕ} {G : LieAlg N}
  {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  (A : Rep G α) (B : Rep G β)

open Filter Topology

variable {A B} {J : Type} [Fintype J]
  {S : PairSpectrum A (contra A) J} {d : ℕ}

variable {I : Type} [Fintype I] {κ : ℝ} {q : I → ℝ} {s : ℕ}

/-- In each coordinate the split-Casimir steps start positive
and grow by twice the common normalization. -/
structure RootSteps (S : PairSpectrum A (contra A) J) (s : ℕ) (κ : ℝ) (q : I → ℝ) where
  pos : J → I → ℕ
  bound : ∀ j i, pos j i ≤ s
  step : ∀ ⦃j k⦄, S.graph.Adj j k →
    ∃ i, UnitStep (pos j) (pos k) i ∨ UnitStep (pos k) (pos j) i
  gap : ∀ ⦃j k i⦄, UnitStep (pos j) (pos k) i → S.x j - S.x k = 2 * κ * (pos k i + q i)

namespace RootSteps

variable (C : RootSteps S s κ q)
  (hκ : 0 < κ) (hq : ∀ i, 0 < q i)

def labels (δ : ℝ) (z : ℂ) (j : J) := ∏ i, Axis.poly κ δ (q i) s (C.pos j i) z

include hκ in
lemma factor_step {j k : J} {i : I} (hs : UnitStep (C.pos j) (C.pos k) i) (δ : ℝ) (z : ℂ) :
    C.labels δ z j * (z - Complex.I / 2 * ((S.x j:ℂ) - S.x k)) =
      C.labels δ z k * (z + Complex.I / 2 * ((S.x j:ℂ) - S.x k)) := by
  classical
  have hk : C.pos k i < s := by
    have h := C.bound j i
    rw [hs.1] at h
    exact h
  have hf : ∏ l ∈ univ.erase i, Axis.poly κ δ (q l) s (C.pos j l) z =
      ∏ l ∈ univ.erase i, Axis.poly κ δ (q l) s (C.pos k l) z := by
    refine prod_congr rfl fun l hl => ?_
    rw [hs.2 l (mem_erase.mp hl).1]
  have hg : Complex.I / 2 * ((S.x j:ℂ) - S.x k) =
      Complex.I * κ * (C.pos k i + q i:ℝ) := by
    rw [← Complex.ofReal_sub, C.gap hs]
    push_cast
    ring
  rw [labels, labels, hg, ← mul_prod_erase _ _ (mem_univ i),
    ← mul_prod_erase _ (fun l => Axis.poly κ δ (q l) s (C.pos k l) z) (mem_univ i),
    hf, hs.1, mul_right_comm, Axis.poly_step hκ.ne' _ _ hk, mul_right_comm]

include hκ in
lemma ratio (δ : ℝ) (u : ℝ) : S.Ratio u (C.labels δ u) := by
  intro j k he
  obtain ⟨i,h | h⟩ := C.step he
  · exact C.factor_step hκ h δ u
  rw [← neg_sub (S.x k:ℂ), mul_neg, sub_neg_eq_add, ← sub_eq_add_neg]
  exact (C.factor_step hκ h δ u).symm

def leading (C : RootSteps S s κ q) (hκ : 0 < κ) (hq : ∀ i, 0 < q i) : Leading S (Fintype.card I) := by
  let δ := G.Cadj / 4 / κ
  have hd : 0 < δ := div_pos (div_pos G.Cadj_pos (by norm_num)) hκ
  refine ⟨C.labels δ, fun j => Axis.scalar_prod
    (fun i => Axis.poly κ δ (q i) s (C.pos j i)) _ (fun i => Axis.poly_poly _ _ _ _ _),
    C.ratio hκ δ, (fun j => ∑ i, Axis.order δ (q i) s (C.pos j i)), ?_,
    (fun j t => ∏ i, Axis.lead δ (q i) s (C.pos j i) t), ?_, ?_, ?_⟩
  · intro j
    simpa using sum_le_sum (s := univ) (fun i _ => Axis.order_le δ (q i) s (C.pos j i))
  · intro j
    exact continuous_finsetProd _ (fun i _ => Axis.lead_cont _ _ _ _)
  · intro j
    apply prod_ne_zero_iff.mpr
    exact fun i _ => abs_pos.mp (zero_lt_one.trans_le (Axis.lead_lower hd (hq i) _ _))
  · intro j t
    have he : Complex.I * G.Cadj / 4 = Complex.I * (κ*δ:ℝ) := by
      rw [show κ*δ = G.Cadj / 4 by exact mul_div_cancel₀ _ hκ.ne']
      push_cast
      ring
    simp only [he, labels, Axis.poly_factor hκ hd, prod_mul_distrib,
      prod_pow_eq_pow_sum, Complex.ofReal_prod]

/-- One polynomial for all widths and all dual tensor products
with the same normalized root steps. -/
theorem uniform (G : LieAlg N) (hκ : 0 < κ) (hq : ∀ i, 0 < q i) :
    ∃ p : ℕ, ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {A : Rep G ι}
       {K : Type} [Fintype K] {S : PairSpectrum A (contra A) K}
       {s : ℕ} (C : RootSteps S s κ q) (j : K),
       1 ≤ |(C.leading hκ hq).D j| ∧ |(C.leading hκ hq).D j| ≤ (s+1:ℝ)^p := by
  have hd : 0 < G.Cadj / 4 / κ := div_pos (div_pos G.Cadj_pos (by norm_num)) hκ
  choose p hp using fun i => Axis.lead_upper hd (hq i)
  refine ⟨∑ i, p i, ?_⟩
  intro ι _ _ A K _ S s C j
  change 1 ≤ |∏ i, Axis.lead (G.Cadj / 4 / κ) (q i) s (C.pos j i) 0| ∧
    |∏ i, Axis.lead (G.Cadj / 4 / κ) (q i) s (C.pos j i) 0| ≤ _
  rw [abs_prod]
  refine ⟨one_le_prod₀ (fun i _ => Axis.lead_lower hd (hq i) _ _), ?_⟩
  rw [← prod_pow_eq_pow_sum]
  exact prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun i _ => hp i _ _)

end RootSteps

end Kpz.ThermalRegister
