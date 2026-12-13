import Kpz.Profile.ScatterStability
import Kpz.Profile.CoherentIntertwine
import Kpz.Profile.CoherentProduct

/-!
# From two intertwining identities to the displacement of a pair

We evaluate the product at one root and take its linear coefficient.
Each matrix test is allowed a specified integrated coherent error. The
resulting discrepancy in the two planes is polynomial in the inverse
widths and inverse separation, with no dependence on the quantum dimension.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix MeasureTheory Kpz.CurrentBound
open scoped ComplexConjugate

namespace Kpz.Profile

variable {ι d X : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype d] [DecidableEq d]
  [TopologicalSpace X] [MeasurableSpace X] {μ : Measure X}

/-- A pair of complex matrix-valued tests obtained from an exact quantum
intertwining. Only errors on a single bra or ket are used here. -/
def Coherent.realizes (C : Coherent ι X μ) (U : Matrix ι ι ℂ)
    (a b : X → Matrix d d ℂ) (ε : ℝ) : Prop :=
  ∃ A H : Matrix d d (Matrix ι ι ℂ), (∀ i j, U * A i j = H i j * U) ∧
    C.matrixError A a + C.matrixError (Matrix.of fun i j => (H i j)ᴴ)
      (fun y => Matrix.of fun i j => conj (b y i j)) ≤ ε

lemma continuous_hn {A : X → Matrix d d ℂ} (hA : Continuous A) :
    Continuous fun x => hn (A x) := by
  simpa only [Real.sqrt_sq (hn_nonneg _)] using (continuous_hn_sq hA).sqrt

namespace Scatter

variable (a b : RowLabel)

/-- Distance on a pair of planes. -/
def distance (P Q : X → Matrix d d ℂ) (p : X × X) : ℝ :=
  hn (P p.1 - P p.2) + hn (Q p.1 - Q p.2)

/-- Input product at the lower root, before interchanging the two labels. -/
def input (P Q : Matrix d d ℂ) : Matrix d d ℂ :=
  a.factor P a.lower * b.factor Q a.lower

variable {P Q : X → Matrix d d ℂ}

lemma continuous_distance (hP : Continuous P) (hQ : Continuous Q) :
    Continuous (distance P Q) :=
  (continuous_hn ((hP.comp continuous_fst).sub (hP.comp continuous_snd))).add
    (continuous_hn ((hQ.comp continuous_fst).sub (hQ.comp continuous_snd)))

lemma continuous_factor (z : ℂ) (hP : Continuous P) :
    Continuous fun x => a.factor (P x) z :=
  continuous_const.add ((continuous_const (y := a.upper - a.lower)).smul hP)

lemma continuous_input (hP : Continuous P) (hQ : Continuous Q) :
    Continuous fun x => input a b (P x) (Q x) :=
  (continuous_factor a a.lower hP).matrix_mul (continuous_factor b a.lower hQ)

lemma continuous_value (hP : Continuous P) (hQ : Continuous Q) :
    Continuous fun x => value a b (P x) (Q x) :=
  (continuous_factor b a.lower hQ).matrix_mul (continuous_factor a a.lower hP)

lemma continuous_slope (hP : Continuous P) (hQ : Continuous Q) :
    Continuous fun x => slope a b (P x) (Q x) :=
  (continuous_factor b 0 hQ).add (continuous_factor a 0 hP)

variable [CompactSpace X] [OpensMeasurableSpace X] [SecondCountableTopology X]
  [IsFiniteMeasure μ] (C : Coherent ι X μ) (J : Interchange ι X μ)

/-- The quadratic displacement of both planes in the coupling. The
matrices realizing the two tests may differ but must use the same
unitary. The errors `ε₀`, `ε₁` may include rounding of the row widths. The first
test is scaled by the larger of one and the rapidity separation. -/
theorem pair_displacement {B ε₀ ε₁ : ℝ} (hB : 1 ≤ B)
    (ha : 1 ≤ B * a.r) (hb : 1 ≤ B * b.r) (hgap : 1 ≤ B * |b.v - a.v|)
    (hcP : Continuous P) (hcQ : Continuous Q)
    (hP : ∀ x, IsStarProjection (P x)) (hQ : ∀ x, IsStarProjection (Q x))
    (hex : ∀ x z, b.factor (Q (J.T x)) z * a.factor (P (J.T x)) z =
      a.factor (P x) z * b.factor (Q x) z)
    (h₀ : C.realizes J.U (fun x => input a b (P x) (Q x))
      (fun y => value a b (P y) (Q y)) (rootScale a b ^ 2 * ε₀))
    (h₁ : C.realizes J.U (fun x => slope a b (P x) (Q x))
      (fun y => slope a b (P y) (Q y)) ε₁) :
    C.displacement J (distance P Q) ≤ 64 * B ^ 4 * (ε₀ + ε₁) := by
  obtain ⟨A, H, h, hcost₀⟩ := h₀
  obtain ⟨A', H', h', hcost₁⟩ := h₁
  have hi := continuous_input a b hcP hcQ
  have hv := continuous_value a b hcP hcQ
  have hs := continuous_slope a b hcP hcQ
  let F (p : X × X) :=
    (hn (value a b (P p.2) (Q p.2) - input a b (P p.1) (Q p.1)) / rootScale a b) ^ 2
  let G (p : X × X) := hn (slope a b (P p.2) (Q p.2) - slope a b (P p.1) (Q p.1)) ^ 2
  have hF : Continuous F :=
    ((continuous_hn ((hv.comp continuous_snd).sub (hi.comp continuous_fst))).div_const _).pow 2
  have hG : Continuous G := continuous_hn_sq ((hs.comp continuous_snd).sub (hs.comp continuous_fst))
  have he₀ : C.coupled J.U F ≤ 2 * ε₀ := by
    have hi₀ := (C.intertwining_matrix (A := A) (H := H) J.unitary h hi hv).trans
      (mul_le_mul_of_nonneg_left hcost₀ (by norm_num))
    have hscale := rootScale_pos a b
    simp only [F, div_pow]
    simp only [div_eq_inv_mul]
    rw [C.coupled_const_mul, inv_mul_le_iff₀ (by positivity)]
    exact hi₀.trans_eq (by ring)
  have he₁ : C.coupled J.U G ≤ 2 * ε₁ :=
    (C.intertwining_matrix (A := A') (H := H') J.unitary h' hs hs).trans
      (mul_le_mul_of_nonneg_left hcost₁ (by norm_num))
  calc
    _ ≤ C.coupled J.U (fun p => 32 * B ^ 4 * (F p + G p)) := by
      refine C.coupled_mono J.U (((continuous_distance hcP hcQ).comp
        ((J.cont.comp continuous_fst).prodMk continuous_snd)).pow 2)
        (continuous_const.mul (hF.add hG)) ?_
      rintro ⟨x, y⟩
      have hev : value a b (P (J.T x)) (Q (J.T x)) = input a b (P x) (Q x) := hex x a.lower
      have hes := slope_eq_of_product a b (hex x)
      have he := pair_stability a b hB ha hb hgap (hP (J.T x)) (hQ (J.T x)) (hP y)
        (hQ y)
      rw [hev, hes, show hn (input a b (P x) (Q x) - value a b (P y) (Q y)) =
        hn (value a b (P y) (Q y) - input a b (P x) (Q x)) by
          rw [← hn_neg, neg_sub],
        show hn (slope a b (P x) (Q x) - slope a b (P y) (Q y)) =
          hn (slope a b (P y) (Q y) - slope a b (P x) (Q x)) by
          rw [← hn_neg, neg_sub]] at he
      exact he
    _ ≤ 32 * B ^ 4 * (2 * ε₀ + 2 * ε₁) := by
      rw [C.coupled_const_mul, C.coupled_add _ hF hG]
      exact mul_le_mul_of_nonneg_left (add_le_add he₀ he₁) (by positivity)
    _ = _ := by ring

end Scatter
end Kpz.Profile
