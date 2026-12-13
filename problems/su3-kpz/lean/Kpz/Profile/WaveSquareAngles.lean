module

public import Kpz.Profile.WaveSquareRanks
public import Kpz.Profile.WaveSquareSampling

/-!
# Projection estimates for overlapping rank intervals

The estimates allow for rounding the dimensions to integers. Short
intervals at either endpoint can give the identity or zero in place
of a projection between two random subspaces.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Matrix
open scoped Matrix.Norms.L2Operator

namespace Kpz.Profile.UniformColour.Certificate.Square

open Rotation

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {m k : ℕ} {w a b i R : ℝ} {g : Ω → ℝ}

def UnitBound (μ : Measure Ω) (g : Ω → ℝ) : Prop :=
  AEStronglyMeasurable g μ ∧ ∀ᵐ ω ∂μ, ‖g ω‖ ≤ 1

theorem UnitBound.control (h : UnitBound μ g) (hk : 0 < k) (hr : 1 ≤ R) :
    Control μ k g R :=
  ((Control.const (μ:=μ) hk zero_le_one).mono h.1
    (by simpa using h.2)).relax hr

/-- The first two dimensions are upper bounds. The ambient dimension
is bounded from below. -/
def Forward (μ : Measure Ω) (g : Ω → ℝ) (P Q N : ℝ) : Prop :=
  ∃ (p q D : ℕ), p ≤ P ∧ q ≤ Q ∧ N ≤ D ∧
  0 < p ∧ 0 < q ∧
  ∃ (W : Matrix (Fin D) (Fin q) ℂ) (V : Matrix (Fin D) (Fin p) ℂ),
    Wᴴ*W = 1 ∧ Vᴴ*V = 1 ∧
    IdentDistrib g (fun G => ‖overlap W V G‖) μ (haar D)

/-- For the inverse projection, it is the surplus dimension that must
be bounded from below. -/
def Backward (μ : Measure Ω) (g : Ω → ℝ) (J Q N : ℝ) : Prop :=
  UnitBound μ g ∨
  ∃ (p q D : ℕ), 0 < p ∧ J ≤ (q:ℝ)-p ∧ q ≤ Q ∧ D ≤ N ∧
  q ≤ D ∧
  ∃ (W : Matrix (Fin D) (Fin q) ℂ) (V : Matrix (Fin D) (Fin p) ℂ),
    Wᴴ*W = 1 ∧ Vᴴ*V = 1 ∧
    IdentDistrib g (fun G => ‖dual (overlap W V G)‖) μ (haar D)

omit [IsProbabilityMeasure μ] in
private theorem forward (s : RankScale m k w) (hi : 0 < i)
    (h : Forward μ g (2.01*w) (a*w) (0.99*i*w))
    (hb : 0 ≤ b) (hr : 3*4.01*(a+2) ≤ b^2*0.99*1.99) :
    Control μ (16*k) g (b/√i) := by
  obtain ⟨p,q,D,hp,hq,hd,hp₀,hq₀,W,V,hw',hv',hlaw⟩ := h
  let l := ⌊2*w⌋₊
  have hw := s.width_pos
  have hD : 0 < D := by exact_mod_cast (show (0:ℝ) < D from lt_of_lt_of_le (by positivity) hd)
  have ht₀ : 16*k ≤ l := s.test_length
  have hl : 0 < l := by have := s.pos; omega
  have hu : (p:ℝ)+l ≤ 4.01*w := by
    linarith only [hp,show (l:ℝ) ≤ 2*w from s.test_floor.2]
  have hv : (q:ℝ)+l ≤ (a+2)*w := by
    linarith only [hq,show (l:ℝ) ≤ 2*w from s.test_floor.2]
  have ht := direct_probe W V hq₀ ⟨0,hp₀⟩
  refine ((ht.upper hD hl (Filter.Eventually.of_forall
    (direct_score W V hw' hv' hq₀ _)) (R:=b/√i) (by positivity) ?_).restrict
      (by omega)).with_law hlaw
  calc
    _ ≤ 3 * (4.01*w) * ((a+2)*w) :=
      mul_le_mul (mul_le_mul Real.exp_one_lt_three.le hu (by positivity) (by norm_num))
        hv (by positivity) (by positivity)
    _ ≤ (b/√i)^2 * (0.99*i*w) * (1.99*w) := by
      rw [div_pow,Real.sq_sqrt hi.le]
      field_simp
      exact hr
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left hd (sq_nonneg _))
      s.test_floor.1 (by positivity) (by positivity)

private theorem backward (s : RankScale m k w)
    (h : Backward μ g (0.99*w) (a*w) (b*w))
    (hr : 1 ≤ R) (hb : 16*b*a ≤ R^2*0.99^2) :
    Control μ (16*k) g R := by
  rcases h with hu|⟨p,q,D,hp,hj,hq,hd,hqD,W,V,hw',hv',hlaw⟩
  · exact hu.control (by have := s.pos; omega) hr
  have hh := s.half_gap hj
  have ht := inverse_probe W V (by omega) ⟨0,hp⟩
  refine (((ht.lower hp hh.1 rfl (Filter.Eventually.of_forall
    (inverse_score W V hw' hv' (by omega) hqD _))).restrict hh.2).relax ?_).with_law hlaw
  have hw := s.width_pos
  have hR := zero_lt_one.trans_le hr
  have hj' : 0 < (q:ℝ)-p := lt_of_lt_of_le (by positivity) hj
  apply (div_le_iff₀ hj').mpr
  apply le_trans _ (mul_le_mul_of_nonneg_left hj hR.le)
  rw [← sq_le_sq₀ (by positivity) (by positivity),mul_pow,Real.sq_sqrt (by positivity)]
  have hd' : 0 ≤ b*w := (Nat.cast_nonneg _).trans hd
  have hv := mul_le_mul hd hq (Nat.cast_nonneg _) hd'
  linarith only [hv,mul_le_mul_of_nonneg_right hb (sq_nonneg w)]

omit [IsProbabilityMeasure μ] in
theorem forward_pair (s : RankScale m k w) (hi : 0 < i)
    (h : Forward μ g (2.01*w) (2.01*w) (0.99*i*w)) :
    Control μ (16*k) g (5/√i) :=
  forward s hi h (by norm_num) (by norm_num)

theorem forward_quotient (s : RankScale m k w) (hi : 1 ≤ i)
    (h : (i ≤ 3 ∧ UnitBound μ g) ∨ Forward μ g (2.01*w) (3.01*w) (0.99*i*w)) :
    Control μ (16*k) g (6/√i) := by
  have hi' := zero_lt_one.trans_le hi
  rcases h with ⟨h₃,hu⟩|h
  · apply hu.control (by have := s.pos; omega)
    rw [le_div_iff₀ (by positivity),one_mul,Real.sqrt_le_iff]
    exact ⟨by norm_num,by linarith⟩
  exact forward s hi' h (by norm_num) (by norm_num)

theorem backward_quotient (s : RankScale m k w) (hi : 1 ≤ i)
    (h : Backward μ g (0.99*w) (3.01*w) (i*w)) :
    Control μ (16*k) g (7.1*√i) := by
  have hi' := zero_lt_one.trans_le hi
  apply backward s h
  · have hs : 1 ≤ √i := by rw [Real.le_sqrt (by norm_num) hi'.le]; simpa using hi
    linarith
  rw [mul_pow,Real.sq_sqrt hi'.le]
  linarith

theorem backward_block (s : RankScale m k w)
    (h : Backward μ g (0.99*w) (m*w) (m*w)) :
    Control μ (16*k) g (4.1*m) := by
  have hm : 1 ≤ (m:ℝ) := by exact_mod_cast (show 1 ≤ m from s.blocks)
  apply backward s h (by linarith)
  nlinarith

end Kpz.Profile.UniformColour.Certificate.Square
