module

public import Kpz.Profile.WaveUniformSample
public import Kpz.Profile.WaveUniformTailBound

/-!
# Counting large stretches after a column deletion

In every block choose the largest singular value of the inverse
projection. Removing that one value before counting the rest lowers
the cost of deleting j columns from j to j−1. This gives a single
estimate valid for all thresholds.
-/

@[expose] public section

noncomputable section

open Real Set MeasureTheory
open scoped ENNReal

namespace Kpz.Profile.UniformColour.Certificate.Angular

variable {Ξ : Type*} [MeasurableSpace Ξ] {ν : Measure Ξ} {n t : ℕ}

/-- The selected index in each block records a largest stretch. -/
structure Groups (n t : ℕ) where
  label : Fin n → Fin t
  peak : Fin t → Fin n
  section_eq : ∀ b, label (peak b) = b

namespace Groups

def hit (u x : ℝ) : ℝ := if u < x then 1 else 0

lemma hit_integrable [IsFiniteMeasure ν] {f : Ξ → ℝ} (hf : Measurable f) (u : ℝ) :
    Integrable (fun ξ => hit u (f ξ)) ν := by
  let S := {ξ | u < f ξ}
  have hs : MeasurableSet S := measurableSet_lt measurable_const hf
  convert (integrable_const (μ := ν) (1:ℝ)).indicator hs using 1
  funext ξ
  simp [S,Set.indicator,hit]

lemma draw_hit [IsProbabilityMeasure ν] (hn : 0 < n) {f : Ξ × Fin n → ℝ}
    (hf : Measurable f) (u : ℝ) :
    (Factor.draw ν n).real {p | u < f p} = (∫ ξ, ∑ i, hit u (f (ξ,i)) ∂ν) / n := by
  let _ := Factor.draw_probability ν hn
  have hs : MeasurableSet {p | u < f p} := measurableSet_lt measurable_const hf
  rw [← integral_indicator_one hs,Factor.draw_integral hn
    (show Integrable ({p | u < f p}.indicator (1 : Ξ × Fin n → ℝ)) (Factor.draw ν n) from
      (integrable_const (1:ℝ)).indicator hs)]
  simp only [Set.indicator,mem_ofPred_eq,Pi.one_apply,hit]

variable (P : Groups n t)

def block (b : Fin t) := Finset.univ.filter fun i => P.label i = b

def width (b : Fin t) := (P.block b).card

lemma peak_mem (b : Fin t) : P.peak b ∈ P.block b := by simp [block,P.section_eq]

lemma width_pos (b : Fin t) : 0 < P.width b := Finset.card_pos.mpr ⟨_,P.peak_mem b⟩

lemma blocks_sum (x : Fin n → ℝ) : ∑ b, ∑ i ∈ P.block b, x i = ∑ i, x i :=
  Finset.sum_fiberwise _ P.label x

lemma total : (∑ b, (P.width b : ℝ)) = n := by
  simpa [width] using P.blocks_sum (fun _ => (1:ℝ))

def rest (f : Ξ × Fin n → ℝ) (p : Ξ × Fin n) :=
  if p.2 = P.peak (P.label p.2) then 0 else f p

lemma rest_measurable {f : Ξ × Fin n → ℝ} (hf : Measurable f) : Measurable (P.rest f) := by
  apply measurable_from_prod_countable_left
  intro i
  by_cases he : i = P.peak (P.label i)
  · simpa only [rest,ite_eq_left he] using (measurable_const : Measurable (fun _ : Ξ => (0:ℝ)))
  simpa only [rest,ite_eq_right he,Function.comp_def] using hf.comp
    (show Measurable (fun ξ : Ξ => (ξ,i)) from measurable_id.prodMk measurable_const)

omit [MeasurableSpace Ξ] in
lemma rest_sum (f : Ξ × Fin n → ℝ) (ξ : Ξ) (b : Fin t) (g : ℝ → ℝ) (hg : g 0 = 0) :
    (∑ i ∈ P.block b, g (P.rest f (ξ,i))) + g (f (ξ,P.peak b)) =
      ∑ i ∈ P.block b, g (f (ξ,i)) := by
  rw [← Finset.sum_erase_add _ _ (P.peak_mem b),
    ← Finset.sum_erase_add _ (fun i => g (f (ξ,i))) (P.peak_mem b)]
  rw [show P.rest f (ξ,P.peak b) = 0 by simp [rest,P.section_eq],hg,add_zero]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  have ho := Finset.mem_erase.mp hi
  have he := (Finset.mem_filter.mp ho.2).2
  simp only [rest,he,ite_eq_right ho.1]

variable {P} {f : Ξ × Fin n → ℝ}

/-- After deleting j columns, the sum of inverse squared singular
values controls how many of the original stretches can exceed u.
The function H is this sum, or any larger nonnegative quantity. -/
def Deletion (P : Groups n t) (ν : Measure Ξ) (f : Ξ × Fin n → ℝ) : Prop :=
  ∀ (b : Fin t) (j : ℕ), 0 < j → j < P.width b →
    ∃ H : Ξ → ℝ, Integrable H ν ∧ (∫ ξ, H ξ ∂ν) ≤ (n:ℝ)*P.width b/j ∧
      ∀ᵐ ξ ∂ν, 0 ≤ H ξ ∧ ∀ u : ℝ, 1 ≤ u →
        ((∑ i ∈ P.block b, hit u (f (ξ,i))) - j) * u^2 ≤ H ξ

def Largest (P : Groups n t) (ν : Measure Ξ) (f : Ξ × Fin n → ℝ) : Prop :=
  ∀ᵐ ξ ∂ν, ∀ b : Fin t, ∀ i ∈ P.block b, f (ξ,i) ≤ f (ξ,P.peak b)

omit [MeasurableSpace Ξ] in
private lemma count_discount (ξ : Ξ) (b : Fin t) {j : ℕ} {u Y : ℝ}
    (hj : 0 < j) (hu : 1 ≤ u) (hy : 0 ≤ Y)
    (hp : ∀ i ∈ P.block b, f (ξ,i) ≤ f (ξ,P.peak b))
    (hh : ((∑ i ∈ P.block b, hit u (f (ξ,i))) - j) * u^2 ≤ Y) :
    ∑ i ∈ P.block b, hit u (P.rest f (ξ,i)) ≤ (j:ℝ)-1 + Y/u^2 := by
  have hu' := zero_lt_one.trans_le hu
  have he := P.rest_sum f ξ b (hit u) (by simp [hit,hu'.not_gt])
  by_cases h : u < f (ξ,P.peak b)
  · rw [show hit u (f (ξ,P.peak b)) = 1 from ite_eq_left h] at he
    linarith only [he,(le_div_iff₀ (by positivity : 0 < u^2)).mpr hh]
  have h₀ : (∑ i ∈ P.block b, hit u (f (ξ,i))) = 0 :=
    Finset.sum_eq_zero fun i hi => ite_eq_right (not_lt.mpr ((hp i hi).trans (le_of_not_gt h)))
  rw [show hit u (f (ξ,P.peak b)) = 0 from ite_eq_right h,add_zero,h₀] at he
  rw [he]
  exact add_nonneg (sub_nonneg.mpr (by exact_mod_cast hj)) (by positivity)

variable [IsProbabilityMeasure ν]

lemma Deletion.delete (h : Deletion P ν f) (b : Fin t) {j : ℕ} (hj : 0 < j) :
    ∃ H : Ξ → ℝ, Integrable H ν ∧ (∫ ξ, H ξ ∂ν) ≤ (n:ℝ)*P.width b/j ∧
      ∀ᵐ ξ ∂ν, 0 ≤ H ξ ∧ ∀ u : ℝ, 1 ≤ u →
        ((∑ i ∈ P.block b, hit u (f (ξ,i))) - j) * u^2 ≤ H ξ := by
  rcases lt_or_ge j (P.width b) with hk|hk
  · exact h b j hj hk
  refine ⟨fun _ => 0,integrable_const _,by rw [integral_zero]; positivity,
    .of_forall fun ξ => ⟨le_rfl,?_⟩⟩
  intro u _
  apply mul_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
  rw [sub_nonpos]
  have he := Finset.sum_le_card_nsmul (P.block b) (fun i => hit u (f (ξ,i))) 1
    (fun i _ => by unfold hit; split <;> norm_num)
  simp only [nsmul_eq_mul,mul_one] at he
  exact he.trans (by exact_mod_cast hk)

lemma block_integrable (P : Groups n t) (hf : Measurable f) (b : Fin t) (u : ℝ) :
    Integrable (fun ξ => ∑ i ∈ P.block b, hit u (P.rest f (ξ,i))) ν :=
  integrable_finsetSum _ fun i _ => hit_integrable
    ((P.rest_measurable hf).comp (show Measurable fun ξ : Ξ => (ξ,i) from
      measurable_id.prodMk measurable_const)) u

lemma Deletion.expected (h : Deletion P ν f) (hp : Largest P ν f)
    (hf : Measurable f) (hn : 0 < n) (b : Fin t) {u : ℝ} (hu : 1 ≤ u) :
    (∫ ξ, ∑ i ∈ P.block b, hit u (P.rest f (ξ,i)) ∂ν) ≤
      2*(√((n:ℝ)*P.width b)/u) := by
  let y := √((n:ℝ)*P.width b)/u
  let j := ⌈y⌉₊
  have hu' := zero_lt_one.trans_le hu
  have hk := P.width_pos b
  have hy : 0 < y := by unfold y; positivity
  have h₀ : y ≤ (j:ℝ) := Nat.le_ceil _
  have h₁ : (j:ℝ) < y+1 := Nat.ceil_lt_add_one hy.le
  have hj : 0 < j := by exact_mod_cast hy.trans_le h₀
  obtain ⟨H,hi,he,hh⟩ := h.delete b hj
  have hv : Integrable (fun ξ => (j:ℝ)-1+H ξ/u^2) ν :=
    (integrable_const _).add (hi.div_const _)
  refine (integral_mono_ae (P.block_integrable hf b u) hv ?_).trans ?_
  · filter_upwards [hp,hh] with ξ hξ hg
    exact count_discount ξ b hj hu hg.1 (hξ b) (hg.2 _ hu)
  rw [integral_add (integrable_const _) (hi.div_const _),integral_const,probReal_univ,
    one_smul,integral_div]
  have h₂ : ((n:ℝ)*P.width b/j)/u^2 = y^2/j := by
    unfold y
    rw [div_pow,Real.sq_sqrt (by positivity),div_right_comm]
  have h₃ : y^2/j ≤ y := by
    rw [div_le_iff₀ (by positivity),sq]
    exact mul_le_mul_of_nonneg_left h₀ hy.le
  change _ ≤ 2*y
  linarith only [h₁,h₂,h₃,div_le_div_of_nonneg_right he (sq_nonneg u)]

lemma width_sum_bound (P : Groups n t) {u : ℝ} (hu : 0 < u) :
    (∑ b, 2*(√((n:ℝ)*P.width b)/u)) ≤ 2*√t/u*n := by
  have he := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun _ : Fin t => (1:ℝ))
    (fun b => √((n:ℝ)*P.width b))
  simp only [one_mul,one_pow,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,
    Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)),← Finset.mul_sum,P.total,
    Real.sqrt_mul_self (Nat.cast_nonneg _)] at he
  rw [← Finset.mul_sum,← Finset.sum_div]
  refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right he hu.le)
    (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_
  ring

theorem Deletion.tail (h : Deletion P ν f) (hp : Largest P ν f)
    (hf : Measurable f) (hn : 0 < n) {u : ℝ} (hu : 1 ≤ u) :
    Factor.draw ν n {p | u < P.rest f p} ≤ ENNReal.ofReal (2*√t/u) := by
  let _ := Factor.draw_probability ν hn
  rw [← ofReal_measureReal (μ := Factor.draw ν n) (s := {p | u < P.rest f p}),
    draw_hit hn (P.rest_measurable hf)]
  apply ENNReal.ofReal_le_ofReal
  rw [div_le_iff₀ (by positivity)]
  have he (ξ : Ξ) := P.blocks_sum (fun i => hit u (P.rest f (ξ,i)))
  simp_rw [← he]
  rw [integral_finsetSum _ (f := fun b ξ => ∑ i ∈ P.block b, hit u (P.rest f (ξ,i)))
    (fun b _ => P.block_integrable hf b u)]
  exact (Finset.sum_le_sum (fun b _ => h.expected hp hf hn b hu)).trans
    (width_sum_bound P (zero_lt_one.trans_le hu))

end Groups

end Kpz.Profile.UniformColour.Certificate.Angular
