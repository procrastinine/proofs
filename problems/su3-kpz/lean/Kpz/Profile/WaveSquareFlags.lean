module

public import Kpz.Profile.WaveSquareRows
public import Kpz.Profile.WaveSquareSegment
public import Kpz.Profile.WaveSquareSplitting
public import Kpz.Profile.WaveUniformLarge

/-!
# The extreme norm from local flag and segment tests

For a fixed spectral point, the two ends of a transported flag need
only satisfy their marginal projection laws. Hölder's inequality
allows arbitrary dependence across the ends, the two segments, and
all rank intervals.
-/

@[expose] public section

noncomputable section

open MeasureTheory Real
open scoped Matrix.Norms.L2Operator

namespace Kpz.Profile.UniformColour.Certificate.Square

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {n m k : ℕ} {w A : ℝ} {W : Ω → Operator n} {S : Ω → Split n m}

structure Flags (μ : Measure Ω) (w A : ℝ) (W : Ω → Operator n)
    (S : Ω → Split n m) : Prop where
  measurable : AEStronglyMeasurable (fun x => ‖W x‖) μ
  valid : ∀ᵐ x ∂μ, (S x).Valid (W x) A
  R₀ : ∀ j, Backward μ (fun x => ‖(S x).R₀ j‖) (0.99*w) (m*w) (m*w)
  B : ∀ j, Backward μ (fun x => ‖(S x).B j‖) (0.99*w) (m*w) (m*w)
  quotient : ∀ i : Fin m,
    ((i.val:ℝ)+1 ≤ 3 ∧ UnitBound μ (fun x => ‖(S x).X i * (S x).E i‖)) ∨
      Forward μ (fun x => ‖(S x).X i * (S x).E i‖) (2.01*w) (3.01*w)
        (0.99*(i.val+1:ℝ)*w)
  lift : ∀ i : Fin m, Backward μ (fun x => ‖(S x).L i‖) (0.99*w) (3.01*w) ((i.val+1:ℝ)*w)
  target : ∀ i j : Fin m, PairTest μ w i j (fun x => ‖(S x).E' i * (S x).E' j‖)
  source : ∀ i j : Fin m, PairTest μ w i j (fun x => ‖(S x).F i * (S x).F j‖)
  first : ∀ i k, RankScale m k w → Control μ (16*k) (fun x => ‖(S x).M i‖) (exp 2.3)
  second : ∀ i k, RankScale m k w → Control μ (16*k) (fun x => ‖(S x).N i‖) (exp 2.3)

namespace Flags

private theorem price (s : RankScale m k w) (h : Flags μ w A W S) (j : Fin (m+1)) :
    Control μ (16*k) (fun x => (S x).price j) (8.2*m) := by
  have hp := s.pos
  exact ((backward_block s (h.R₀ j)).add (backward_block s (h.B j))
    (by positivity)).relax (by linarith)

private theorem projections (s : RankScale m k w) (h : Flags μ w A W S) (i : Fin m) :
    Control μ (8*k) (fun x => ‖(S x).X i * (S x).E i‖ * ‖(S x).L i‖) (6*7.1) := by
  have hi : 1 ≤ (i.val:ℝ)+1 := by simp
  have hj : 0 < √((i.val:ℝ)+1) := by positivity
  have hf := forward_quotient s hi (h.quotient i)
  have hb := backward_quotient s hi (h.lift i)
  rw [show 16*k = 2*(8*k) by omega] at hf hb
  exact (hf.mul hb).relax (by field_simp; exact le_rfl)

omit [IsProbabilityMeasure μ] in
private theorem segment_pair (s : RankScale m k w) (h : Flags μ w A W S) (i : Fin m) :
    Control μ (8*k) (fun x => ‖(S x).M i‖ * ‖(S x).N i‖) 100 := by
  have hf := h.first i k s
  have hb := h.second i k s
  rw [show 16*k = 2*(8*k) by omega] at hf hb
  have he : exp 2.3 ≤ 10 := (le_log_iff_exp_le (by norm_num)).mp log_ten_lower
  exact (hf.mul hb).relax ((mul_le_mul he he (exp_pos _).le
    (by norm_num)).trans (by norm_num))

private theorem block (s : RankScale m k w) (h : Flags μ w A W S) (i : Fin m) :
    Control μ (2*k) (fun x => (S x).size i) (70000*m) := by
  have hp := s.pos
  have hc := (h.price s i.succ).add (h.price s i.castSucc) (by positivity)
  have hx := h.projections s i
  have hy := h.segment_pair s i
  rw [show 8*k = 2*(4*k) by omega] at hx hy
  have hz := hx.mul hy
  rw [show 4*k = 2*(2*k) by omega] at hz
  exact (hz.mul (hc.restrict (by omega))).relax
    (by linarith only [Nat.cast_nonneg (α:=ℝ) m])

private theorem rows (s : RankScale m k w) (h : Flags μ w A W S) :
    Control μ (2*k) (fun x => 1/2 * (row (S x).E' + row (S x).F)) (22*√(m:ℝ)) := by
  have hp := s.pos
  have he := (row_maximum s h.target).add (row_maximum s h.source) (by positivity)
  exact ((he.scale (by norm_num : (0:ℝ) ≤ 1/2)).restrict (by omega)).relax (by linarith)

theorem norm (s : RankScale m k w) (h : Flags μ w A W S) :
    Control μ k (fun x => ‖W x‖) (1.6*10^6*exp A*(m:ℝ)^(3/2:ℝ)) := by
  have hs := s.supremum (by omega) (by positivity) (h.block s)
  have he := (h.rows s).mul (hs.scale (exp_pos A).le)
  apply Control.relax (Control.mono he h.measurable ?_)
  · rw [show (m:ℝ)^(3/2:ℝ) = m * √(m:ℝ) by
      rw [sqrt_eq_rpow,show (3/2:ℝ)=1+1/2 by norm_num,rpow_add_of_nonneg (by positivity) (by norm_num) (by norm_num),rpow_one]]
    linarith only [show 0 ≤ exp A * (m:ℝ) * √(m:ℝ) by positivity]
  filter_upwards [h.valid] with x hx
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  exact hx.bound.trans (Real.le_norm_self _)

end Flags

end Kpz.Profile.UniformColour.Certificate.Square

