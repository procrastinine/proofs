import Kpz.ModeExclusion.ProjectorBlock

/-!
# Thermodynamic limits of two-time measurement cumulants

The open chain is exhausted first, with both block locations and the
lag fixed. The ordered joint moments use Heisenberg evolution on the
later block and the ordinary trace inner product.
-/
noncomputable section
open Matrix Finset MeasureTheory Filter Topology Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Fibre Kpz.Setting
open scoped InnerProductSpace ComplexConjugate

namespace Kpz.ModeExclusion.Microscopic

variable {d : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ}
open Kpz.Yangian Kpz.Yangian.Periodic Kpz.LaxFamily Kpz.Experiment Kpz.ModeExclusion.Microscopic.Interval

variable {b : ℕ → ℤ} {L : ℕ → ℕ}

lemma spinOutcomes_joint (hh : qᴴ = q)
    (hframe : ∀ M : ℕ, ∀ᶠ z in atTop, b z ≤ -(M:ℤ) ∧ (M:ℤ)+1 ≤ b z+L z)
    (N t i j k l : ℕ) :
    Tendsto (fun z => joint (spinOutcomes hh N t i j (b z) (L z)) Prod.snd Prod.fst k l)
      atTop (𝓝 (blockProduct q N t i j k l)) := by
  have h := ((swapBond d).tendsto_UΛ_of_frames hframe ((N:ℝ)^3*t)
      (blockPower q N i k)).inner (𝕜 := ℂ) (tendsto_const_nhds (x := blockPower q N j l))
  apply (Complex.continuous_re.continuousAt.tendsto.comp h).congr'
  filter_upwards [measuredSpin_power q hframe N i,measuredSpin_power q hframe N j] with z hi hj
  let T := (N:ℝ)^3*t
  let A := measuredSpin q N j (b z) (L z)
  let B := measuredSpin q N i (b z) (L z)
  change (⟪UΛ (b z) (L z) T (blockPower q N i k),blockPower q N j l⟫_ℂ).re = _
  rw [← inner_conj_symm,Complex.conj_re,← hi k,← hj l,← spinPair_heisenberg,
    spinOutcomes,outcomeLaw_joint,spinUnitary_adjoint,neg_neg]
  have ha : Aᴴ = A := measuredSpin_herm hh N j (b z) (L z)
  rw [spinPair,conjTranspose_pow,ha,ntr,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,
    Nat.cast_pow,heisenberg]

lemma spinOutcomes_centered (hh : qᴴ = q)
    (hframe : ∀ M : ℕ, ∀ᶠ z in atTop, b z ≤ -(M:ℤ) ∧ (M:ℤ)+1 ≤ b z+L z)
    (N t i j : ℕ) :
    ∀ᶠ z in atTop, ∫ x, (x.2 - x.1) ∂spinOutcomes hh N t i j (b z) (L z) = 0 := by
  filter_upwards [spinOutcomes_marginals hh hframe N t i j] with z h
  rw [integral_sub (spinOutcomes_integrable _ _ _ _ _ _ _ Prod.snd)
    (spinOutcomes_integrable _ _ _ _ _ _ _ Prod.fst),sub_eq_zero]
  simpa only [raw,pow_one] using (h 1).2.trans (h 1).1.symm

lemma spinOutcomes_memLp (hh : qᴴ = q) (N t i j : ℕ) (b : ℤ) (L : ℕ)
    (f : ℝ × ℝ → ℝ) {p : ENNReal} (hp : p ≠ 0) (hp' : p ≠ ⊤) :
    MemLp f p (spinOutcomes hh N t i j b L) := by
  rw [← integrable_norm_rpow_iff (spinOutcomes_integrable hh N t i j b L f).1 hp hp']
  exact spinOutcomes_integrable _ _ _ _ _ _ _ _


private lemma cumulant_pair {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X Y : Ω → ℝ} {m : ℕ → ℝ} (hm : ∀ k, raw μ Y k = m k ∧ raw μ X k = m k)
    (hx : MemLp X 4 μ) (hy : MemLp Y 4 μ) :
    cumulant μ (X-Y) =
      2*m 4 - 4*joint μ X Y 3 1 + 6*joint μ X Y 2 2 -
      4*joint μ X Y 1 3 - 3*(2*m 2 - 2*joint μ X Y 1 1)^2 := by
  rw [sub_eq_add_neg,cumulant,raw4_add hx hy.neg,raw2_add hx hy.neg]
  have he (n : ℕ) : raw μ (-Y) n = (-1:ℝ)^n * raw μ Y n := by
    simpa using raw_scale μ Y (-1) n
  have he' (n k : ℕ) : joint μ X (-Y) n k =
      (-1:ℝ)^k * joint μ X Y n k := by
    simp only [joint,Pi.neg_apply,neg_eq_neg_one_mul (Y _),mul_pow,
      mul_left_comm (X _ ^ n),integral_const_mul]
  rw [he,he,he',he',he',he',(hm 4).1,(hm 4).2,(hm 2).1,(hm 2).2]
  ring

lemma spinOutcomes_cumulant (hh : qᴴ = q)
    (hframe : ∀ M : ℕ, ∀ᶠ z in atTop, b z ≤ -(M:ℤ) ∧ (M:ℤ)+1 ≤ b z+L z)
    (N t i j : ℕ) :
    Tendsto (fun z => cumulant (spinOutcomes hh N t i j (b z) (L z)) (fun x => x.2-x.1))
      atTop (𝓝 (blockCumulant q N t i j)) := by
  have h := spinOutcomes_joint hh hframe N t i j
  have hr (a : ℝ) : Tendsto (fun _ : ℕ => a) atTop (𝓝 a) := tendsto_const_nhds
  have h₂ := (hr (2*(blockMoment q N 2).re)).sub ((hr 2).mul (h 1 1))
  have h₄ := (((hr (2*(blockMoment q N 4).re)).sub ((hr 4).mul (h 3 1))).add
    ((hr 6).mul (h 2 2))).sub ((hr 4).mul (h 1 3))
  apply (h₄.sub ((hr 3).mul (h₂.pow 2))).congr'
  filter_upwards [spinOutcomes_marginals hh hframe N t i j] with z hz
  let := spinOutcomes_prob hh N t i j (b z) (L z)
  symm
  apply cumulant_pair (X := Prod.snd) (Y := Prod.fst) (m := fun k => (blockMoment q N k).re) hz <;>
    exact spinOutcomes_memLp _ _ _ _ _ _ _ _ (by norm_num) (by norm_num)

end Kpz.ModeExclusion.Microscopic
