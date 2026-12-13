import Kpz.Profile.LimitPoisson
import Kpz.Profile.LimitComparison

/-!
# Poisson tails for the sum of propagation distances

Each row of a sampled product has its own integer buffer length. The
exponential formula for products controls the sum of the lengths using
only an upper bound for one length and the intensity-weighted mean.
-/
noncomputable section
open Real MeasureTheory ProbabilityTheory Filter Set
open scoped Topology NNReal
namespace Kpz.Profile

variable {X : Type*} [MeasurableSpace X] {b : X → ℕ}
variable {B M : ℝ} {ν : Measure X} [IsProbabilityMeasure ν] {r : ℝ≥0}

/-- Radius of a local observable after a list of buffered truncations. -/
def bufferSum (b : X → ℕ) (s : Sample X) := ∑ j ∈ Finset.range s.1, b (s.2 j)

lemma measurable_bufferSum (hb : Measurable b) : Measurable (bufferSum b) := by
  refine measurable_from_prod_countable_right fun n => ?_
  simp only [bufferSum]
  exact Finset.measurable_sum _ fun j _ => hb.comp (measurable_pi_apply j)

omit [MeasurableSpace X] in
lemma bufferSum_succ (b : X → ℕ) (v : ℕ → X) (m : ℕ) :
    bufferSum b (m+1,v) = bufferSum b (m,v) + b (v m) :=
  Finset.sum_range_succ _ _

omit [MeasurableSpace X] in
lemma length_le_bufferSum (hb : ∀ u, 0 < b u) (s : Sample X) : s.1 ≤ bufferSum b s := by
  calc
    _ = ∑ _ ∈ Finset.range s.1, 1 := by simp
    _ ≤ _ := Finset.sum_le_sum fun _ _ => hb _

private lemma bounded_exponential (hB : 0 < B) {u : ℝ} (hu : 0 ≤ u) (h : u ≤ B) :
    exp (u/(2*B)) ≤ 1 + u/B := by
  have hx : 0 ≤ u/(2*B) := by positivity
  have hy : u/(2*B) ≤ 1/2 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  apply (exp_bound_div_one_sub_of_interval hx (by linarith)).trans
  rw [div_le_iff₀ (by linarith),show u/B = 2*(u/(2*B)) by field_simp]
  nlinarith only [mul_le_mul_of_nonneg_left hy hx]

private lemma exponential_buffer_integrable (r : ℝ≥0) (ν : Measure X) [IsProbabilityMeasure ν]
    (hb : Measurable b) (hB : 0 < B) (hu : ∀ x, (b x : ℝ) ≤ B) :
    Integrable (fun s => exp ((bufferSum b s : ℝ)/(2*B))) (sampleLaw r ν) := by
  have hi := (sample_length r ν).integrable_comp (poisson_exponential r 1).1
  have hm := measurable_bufferSum hb
  refine hi.mono' (by fun_prop) (.of_forall fun s => ?_)
  rw [Real.norm_of_nonneg (exp_pos _).le]
  change exp _ ≤ exp (1*(1+s.1))
  rw [exp_le_exp,div_le_iff₀ (by positivity)]
  have ht : (bufferSum b s : ℝ) ≤ s.1*B := by
    unfold bufferSum
    rw [Nat.cast_sum]
    apply (Finset.sum_le_sum fun j (_ : j ∈ Finset.range s.1) => hu (s.2 j)).trans_eq
    simp
  nlinarith [show (0:ℝ) ≤ (s.1:ℝ)*B by positivity]

/-- Exponential bound using the intensity-weighted mean, with no lower
bound on the Poisson intensity. -/
theorem buffer_exponential (hb : Measurable b) (hB : 0 < B) (hu : ∀ x, (b x : ℝ) ≤ B)
    (hM : (r:ℝ) * (∫ x, (b x : ℝ) ∂ν) ≤ M) :
    (∫ s, exp ((bufferSum b s : ℝ)/(2*B)) ∂sampleLaw r ν) ≤ exp (M/B) := by
  let f := fun x => exp ((b x : ℝ)/(2*B))
  have hf : Measurable f := by unfold f; fun_prop
  have h₁ : (fun s => ((exp ((bufferSum b s : ℝ)/(2*B))) : ℂ)) =
      sampleProduct (fun u => (f u : ℂ)) := by
    funext s
    simp only [bufferSum,sampleProduct,f,Nat.cast_sum,Finset.sum_div,exp_sum,Complex.ofReal_prod]
  have hi : Integrable (fun s => ((exp ((bufferSum b s : ℝ)/(2*B))) : ℂ)) (sampleLaw r ν) :=
    (exponential_buffer_integrable r ν hb hB hu).ofReal
  rw [h₁] at hi
  have he : (∫ s, exp ((bufferSum b s : ℝ)/(2*B)) ∂sampleLaw r ν) =
      exp ((r:ℝ)*((∫ u, f u ∂ν)-1)) := by
    apply Complex.ofReal_injective
    rw [← integral_complex_ofReal,h₁,poisson_product_of_integrable r ν (by fun_prop) hi,
      integral_complex_ofReal]
    push_cast
    rfl
  have hbi : Integrable (fun u => (b u:ℝ)) ν := (integrable_const B).mono' (by fun_prop)
    (.of_forall fun u => by rw [Real.norm_of_nonneg (by positivity)]; exact hu u)
  have hp : Integrable (fun u => 1 + (b u:ℝ)/B) ν := (integrable_const _).add (hbi.div_const _)
  have hq : ∀ u, f u ≤ 1 + (b u:ℝ)/B := fun u => bounded_exponential hB (by positivity) (hu u)
  have hfi : Integrable f ν := hp.mono' hf.aestronglyMeasurable
    (.of_forall fun u => by rw [Real.norm_of_nonneg (exp_pos _).le]; exact hq u)
  have hh := integral_mono hfi hp hq
  rw [integral_add (integrable_const _) (hbi.div_const _),integral_const,
    probReal_univ,one_smul,integral_div] at hh
  rw [he,exp_le_exp]
  calc
    _ ≤ (r:ℝ)*((∫ u, (b u : ℝ) ∂ν)/B) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ ≤ _ := by rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right hM hB.le

theorem buffer_tail (hb : Measurable b) (hB : 0 < B) (hu : ∀ x, (b x : ℝ) ≤ B)
    (hM : (r:ℝ) * (∫ x, (b x : ℝ) ∂ν) ≤ M) {n : ℕ} (hn : 4*M ≤ (n:ℝ)) :
    (sampleLaw r ν).real {s | n < bufferSum b s} ≤ exp (-M/B) := by
  let F := fun s => exp ((bufferSum b s : ℝ)/(2*B))
  have hi : Integrable F (sampleLaw r ν) := exponential_buffer_integrable _ _ hb hB hu
  have hin : {s | n < bufferSum b s} ⊆ {s | exp (2*M/B) ≤ F s} := by
    intro s hs
    change exp _ ≤ exp _
    rw [exp_le_exp,div_le_div_iff₀ hB (by positivity)]
    have h : (n:ℝ) ≤ bufferSum b s := by exact_mod_cast (show n < bufferSum b s from hs).le
    nlinarith only [mul_le_mul_of_nonneg_right (hn.trans h) hB.le]
  have h := mul_meas_ge_le_integral_of_nonneg (.of_forall fun _ => (exp_pos _).le)
    hi (exp (2*M/B))
  apply (measureReal_mono hin).trans
  apply le_of_mul_le_mul_left _ (exp_pos (2*M/B))
  apply (h.trans (buffer_exponential hb hB hu hM)).trans_eq
  rw [← exp_add]
  congr 1
  ring

/-- Upper bound for the buffer of a single row at the rapidity cutoff. -/
def singleBuffer (C α N : ℝ) := C * log (2*N)^2 * N^(2+2*α/3)

/-- Upper bound for the expected sum of the buffers. -/
def meanBuffer (C α N : ℝ) := C * log (2*N)^3 * N^(2+α)

theorem buffer_budget {α C : ℝ} (ha : 0 < α) (ha' : α < 1/100) (hC : 1 ≤ C) :
    ∀ᶠ N : ℝ in atTop, 0 < singleBuffer C α N ∧
      exp (-(meanBuffer C α N)/(singleBuffer C α N)) ≤ N^(-120:ℝ) ∧
      ∃ n : ℕ, 0 < n ∧ 4*meanBuffer C α N ≤ n ∧ (n:ℝ) ≤ 5*meanBuffer C α N ∧
        (n:ℝ) ≤ N^3 := by
  filter_upwards [eventually_ge_atTop (exp 1),eventually_ge_atTop (1:ℝ),
    logarithm_absorption 3 (by norm_num : (0:ℝ) < 1),
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/4)).eventually_ge_atTop (5*C),
    (tendsto_rpow_atTop (by positivity : 0 < α/3)).eventually_ge_atTop 120]
      with N hl hn hlog hc hr
  have hN := zero_lt_one.trans_le hn
  have hC' := zero_lt_one.trans_le hC
  have he : 1 ≤ log (2*N) := (le_log_iff_exp_le (by positivity)).mpr (by linarith)
  have hp := zero_lt_one.trans_le he
  have hm : 1 ≤ meanBuffer C α N := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ he))
    (Real.one_le_rpow hn (by positivity))
  have hm' := zero_lt_one.trans_le hm
  refine ⟨by unfold singleBuffer; positivity,?_,?_⟩
  · have hq : -(meanBuffer C α N)/(singleBuffer C α N) = -(log (2*N)*N^(α/3)) := by
      unfold meanBuffer singleBuffer
      rw [show 2+α = α/3+(2+2*α/3) by ring,Real.rpow_add hN (α/3)]
      field_simp
    rw [hq,Real.rpow_def_of_pos hN (-120:ℝ),exp_le_exp]
    have h := Real.log_le_log hN (by linarith : N ≤ 2*N)
    linarith only [mul_le_mul_of_nonneg_left hr hp.le, h]
  · let n := ⌈4*meanBuffer C α N⌉₊
    have hn₁ : 4*meanBuffer C α N ≤ (n:ℝ) := Nat.le_ceil _
    have hn₂ : (n:ℝ) ≤ 5*meanBuffer C α N := by
      unfold n
      linarith only [hm,Nat.ceil_lt_add_one (by positivity : 0 ≤ 4*meanBuffer C α N)]
    have hn₃ : 0 < (n:ℝ) := by linarith only [hm,hn₁]
    refine ⟨n,by exact_mod_cast hn₃,hn₁,hn₂,hn₂.trans ?_⟩
    unfold meanBuffer
    calc
      _ = (5*C)*log (2*N)^3*N^(2+α) := by ring
      _ ≤ N^(1/4:ℝ)*N^(1/4:ℝ)*N^(2+α) := by gcongr
      _ ≤ _ := by
        rw [← Real.rpow_add hN,← Real.rpow_add hN,← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le hn (by norm_num; linarith)

end Kpz.Profile
