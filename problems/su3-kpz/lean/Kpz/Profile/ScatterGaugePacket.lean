import Kpz.Profile.ScatterGaugeSignal
import Kpz.Profile.ScatterGaugeWindow

/-!
# Sampling a moving packet at successive half periods

A window of finite second moment is enough to control both the
displacement of its centre and the loss of coherence at the grid
nodes. This yields a quantitative estimate in terms of three scales,
the frequency, the square root of the spatial length and the order
of the difference.
-/

noncomputable section
open Real Matrix MeasureTheory Set Filter
open scoped Topology
namespace Kpz.Profile.Gauge

variable {d : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ}
  {G F : ℝ → ℝ} {ν : ProbabilityMeasure ℝ} {P B L R C : ℝ}

lemma component_continuous (hF : Continuous F) (P L s : ℝ) :
    Continuous (component F P L s) := by unfold component; fun_prop

lemma component_bound (hF : ∀ y, |F y| ≤ 1) (P L s z : ℝ) :
    |component F P L s z| ≤ 1 := by
  have h (x y : ℝ) : |F x * cos y| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)).trans (hF x)
  rw [component,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2),div_le_iff₀ (by norm_num)]
  exact (abs_add_le _ _).trans ((add_le_add (h _ _) (h _ _)).trans_eq (by norm_num))

lemma rpow_four_thirds (z : ℝ) : |z|^(4/3:ℝ) ≤ 1+z^2 := by
  rcases le_total 1 |z| with h|h
  · refine le_trans ?_ (le_add_of_nonneg_left (by norm_num : (0:ℝ) ≤ 1))
    rw [←sq_abs z,← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_le h (by norm_num)
  · exact (Real.rpow_le_one (abs_nonneg _) h (by norm_num : (0:ℝ) ≤ 4/3)).trans
      (le_add_of_nonneg_right (sq_nonneg _))

lemma component_error (hg : StrongLimit q G)
    (hd : 2 ≤ d) (hq : qᴴ = q) (h₀ : q ≠ 0) (ht : trace q = 0)
    (hb : 2 ≤ B) (hB : ∀ p, G p ≤ B) (hp : 1 ≤ P) (hl : 1 ≤ L)
    {i : ℕ} (hi : i*spacing P ≤ 1) (z : ℝ) :
    |component (response G) P L (i*spacing P) z - (-1)^i*response G P| ≤
      ((32*B+8)*P^(2/3:ℝ)/L^(4/3:ℝ))*(1+z^2) := by
  let x := 4*(z/L)*(i*spacing P)
  let U := (response G (P+z/L)+response G (P-z/L))/2
  have hp' := zero_lt_one.trans_le hp
  have hl' := zero_lt_one.trans_le hl
  have hb' := zero_lt_one.trans (show (1:ℝ) < B by linarith)
  have he := hg.response_second hd hq h₀ ht hb hB hp (z/L)
  have he' : |U-response G P| ≤ 32*B*P^(2/3:ℝ)/L^(4/3:ℝ)*(1+z^2) := by
    rw [abs_div,abs_of_pos hl',Real.div_rpow (abs_nonneg _) hl'.le] at he
    refine he.trans ?_
    rw [show 32*B*P^(2/3:ℝ)*(|z|^(4/3:ℝ)/L^(4/3:ℝ)) =
      32*B*P^(2/3:ℝ)/L^(4/3:ℝ)*|z|^(4/3:ℝ) by ring]
    exact mul_le_mul_of_nonneg_left (rpow_four_thirds z) (by positivity)
  have hx : |1-cos x| ≤ 8*P^(2/3:ℝ)/L^(4/3:ℝ)*(1+z^2) := by
    rw [abs_of_nonneg (sub_nonneg.mpr (cos_le_one _))]
    have hi' : 0 ≤ i*spacing P := mul_nonneg (Nat.cast_nonneg i) (spacing_pos hp).le
    have hl'' := Real.rpow_le_rpow_of_exponent_le hl (by norm_num : (4/3:ℝ) ≤ 2)
    rw [Real.rpow_two] at hl''
    calc
      _ ≤ x^2/2 := by linarith [Real.one_sub_sq_div_two_le_cos (x := x)]
      _ = 8/L^2*z^2*(i*spacing P)^2 := by unfold x;ring
      _ ≤ 8/L^2*z^2 := mul_le_of_le_one_right (by positivity) (pow_le_one₀ hi' hi)
      _ ≤ _ := by
        have hp'' : 1 ≤ P^(2/3:ℝ) := Real.one_le_rpow hp (by norm_num)
        exact mul_le_mul (div_le_div₀ (by positivity) (by linarith) (by positivity) hl'')
          (le_add_of_nonneg_left (by norm_num)) (sq_nonneg _) (by positivity)
  rw [component_node _ hp,← mul_sub,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
  change |cos x * U-response G P| ≤ _
  rw [show cos x*U-response G P =
    cos x*(U-response G P)-(1-cos x)*response G P by ring]
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_mul]
  exact (add_le_add ((mul_le_of_le_one_left (abs_nonneg _) (abs_cos_le_one _)).trans he')
    ((mul_le_of_le_one_right (abs_nonneg _) (hg.response_bounds hd hq h₀ ht P)).trans
      hx)).trans_eq (by ring)

def windowMass (ν : ProbabilityMeasure ℝ) := ∫ z, 1+z^2 ∂(ν : Measure ℝ)

lemma windowMass_nonneg (ν : ProbabilityMeasure ℝ) : 0 ≤ windowMass ν :=
  integral_nonneg fun _ => by positivity

theorem packet_error (hg : StrongLimit q G)
    (hd : 2 ≤ d) (hq : qᴴ = q) (h₀ : q ≠ 0) (ht : trace q = 0)
    (hb : 2 ≤ B) (hB : ∀ p, G p ≤ B) (hp : 1 ≤ P) (hl : 1 ≤ L)
    (hν : Integrable (fun z => z^2) (ν : Measure ℝ))
    {i : ℕ} (hi : i*spacing P ≤ 1) :
    |packet ν (response G) P L (i*spacing P) - (-1)^i*response G P| ≤
      ((32*B+8)*P^(2/3:ℝ)/L^(4/3:ℝ))*windowMass ν := by
  let f := component (response G) P L (i*spacing P)
  have h : Integrable f (ν : Measure ℝ) :=
    (integrable_const (1:ℝ)).mono' (component_continuous hg.response_continuous _ _ _).aestronglyMeasurable
      (.of_forall fun z => (Real.norm_eq_abs _).le.trans
        (component_bound (hg.response_bounds hd hq h₀ ht) _ _ _ _))
  let c := (-1)^i*response G P
  have he : (∫ _ : ℝ, c ∂(ν : Measure ℝ)) = c := by simp
  change |(∫ z, f z ∂(ν : Measure ℝ))-c| ≤ _
  rw [← he,← integral_sub h (integrable_const _),←Real.norm_eq_abs,
    windowMass,← integral_const_mul]
  refine norm_integral_le_of_norm_le (((integrable_const _).add hν).const_mul _)
    (.of_forall fun z => ?_)
  rw [Real.norm_eq_abs]
  exact component_error hg hd hq h₀ ht hb hB hp hl hi z

end Kpz.Profile.Gauge
