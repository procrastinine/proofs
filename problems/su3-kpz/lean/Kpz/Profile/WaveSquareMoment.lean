module

public import Kpz.Profile.WaveSquareStretch
public import Kpz.Profile.WaveSquareFlags
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# From the singular value estimate to a bound on the mean kernel

Both matrices in the normalized trace come from a common sample. A marginal
estimate on each extreme singular value controls the product without any
independence assumption.
-/

@[expose] public section

noncomputable section

open Real Set Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator ENNReal

namespace Kpz.Profile.UniformColour.Certificate.Square

variable {m : ℕ} {l r h : ℝ} {a : ℂ}

def extreme (X : Operator m) : ℝ := max ‖X‖ ‖X⁻¹‖

def normalized (X : Operator m) : ℂ := (m:ℂ)⁻¹ * trace X

def order (m : ℕ) (l : ℝ) (a : ℂ) : ℕ := ⌊√(m/(ranks l a:ℝ))⌋₊

def momentBound (l : ℝ) (a : ℂ) : ℝ :=
  2*10^6*exp (drift l a) * (ranks l a:ℝ)^(3/2:ℝ)

/-- For a real spectral parameter the loop is unitary. A parameter
in the other half-plane can be treated by the adjoint relation. -/
def Transport {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    (W : Ω → Operator m) (l : ℝ) (a : ℂ) : Prop :=
  UnitBound ν (fun x => ‖W x‖) ∨
  ∃ S : Ω → Split m (ranks l a),
    Flags ν (m/(ranks l a:ℝ)) (drift l a) W S ∨
    Flags ν (m/(ranks l a:ℝ)) (drift l a) (fun x => (W x)ᴴ) S

/-- At each spectral parameter use the local projection and segment
laws, once for each direction of transport. -/
structure TransportLaw {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    (W : ℂ → Ω → Operator m) (l : ℝ) : Prop where
  tests : ∀ a : ℂ, 0 ≤ l → a ≠ 0 → 10^18*(ranks l a:ℝ)^2 ≤ m →
    Transport ν (W a) l a ∧ Transport ν (fun x => (W a x)⁻¹) l a

private lemma diagonal_entry (X : Operator m) (i : Fin m) : ‖X i i‖ ≤ ‖X‖ := by
  let v : EuclideanSpace ℂ (Fin m) := PiLp.single 2 i 1
  have hv : ‖v‖ = 1 := by simp [v]
  have hm := X.l2_opNorm_mulVec v
  rw [hv,mul_one] at hm
  have he := (PiLp.norm_apply_le _ i).trans hm
  simpa [v,PiLp.ofLp_single,Matrix.mulVec_single_one] using he

lemma normalized_le (X : Operator m) (hm : 0 < m) : ‖normalized X‖ ≤ ‖X‖ := by
  rw [normalized,norm_mul,norm_inv,Complex.norm_natCast,trace]
  have hn : (m:ℝ) ≠ 0 := by positivity
  apply (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
    (Finset.sum_le_sum fun i _ => diagonal_entry X i)) (by positivity :
      0 ≤ (m:ℝ)⁻¹)).trans
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    inv_mul_cancel_left₀ hn]

lemma product_le (X Y : Operator m) (hm : 0 < m) :
    ‖normalized (X⁻¹*Y)‖ ≤ (‖extreme X‖^2 + ‖extreme Y‖^2)/2 := by
  apply ((normalized_le _ hm).trans (norm_mul_le _ _)).trans
  have he : ‖X⁻¹‖ ≤ ‖extreme X‖ := by
    rw [Real.norm_eq_abs]
    exact (le_max_right _ _).trans (le_abs_self _)
  have hf : ‖Y‖ ≤ ‖extreme Y‖ := by
    rw [Real.norm_eq_abs]
    exact (le_max_left _ _).trans (le_abs_self _)
  apply (mul_le_mul he hf (norm_nonneg _) (norm_nonneg _)).trans
  nlinarith only [sq_nonneg (‖extreme X‖ - ‖extreme Y‖)]

lemma scale_at (hl : 0 ≤ l) (hm : 10^18*(ranks l a:ℝ)^2 ≤ m) :
    RankScale (ranks l a) (order m l a) (m/(ranks l a:ℝ)) := by
  have hp : 0 < (ranks l a:ℝ) := by
    apply lt_of_lt_of_le _ (Nat.le_ceil _)
    unfold past future
    positivity
  refine ⟨Nat.cast_pos.mp hp,?_,rfl⟩
  rw [le_div_iff₀ hp]
  linarith only [hm]

variable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
  {W : ℂ → Ω → Operator m}

lemma Transport.bound {U : Ω → Operator m} (h : Transport ν U l a)
    (s : RankScale (ranks l a) (order m l a) (m/(ranks l a:ℝ))) :
    Control ν (order m l a) (fun x => ‖U x‖)
      (1.6*10^6*exp (drift l a)*(ranks l a:ℝ)^(3/2:ℝ)) := by
  rcases h with hu|⟨S,h|h⟩
  · apply hu.control s.pos
    have he : 1 ≤ exp (drift l a) := one_le_exp (abs_nonneg _)
    have hr : 1 ≤ (ranks l a:ℝ) := by exact_mod_cast (show 1 ≤ ranks l a from s.blocks)
    exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by norm_num) he)
      (Real.one_le_rpow hr (by norm_num))
  · exact h.norm s
  · simpa only [l2_opNorm_conjTranspose] using h.norm s

/-- The moment bound concerns only the distribution of the loop.
It is unchanged when auxiliary random flags are integrated out. -/
structure Law {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    (W : ℂ → Ω → Operator m) (l : ℝ) : Prop where
  estimate : ∀ {a : ℂ}, 0 ≤ l → a ≠ 0 → 10^18*(ranks l a:ℝ)^2 ≤ m →
    Control ν (order m l a) (extreme ∘ W a) (momentBound l a)

theorem TransportLaw.law (h : TransportLaw ν W l) : Law ν W l := by
  constructor
  intro a hl ha hm
  have s := scale_at hl hm
  obtain ⟨hg,hi⟩ := h.tests a hl ha hm
  let f : Bool → Ω → ℝ := fun b => if b then (fun x => ‖W a x‖) else (fun x => ‖(W a x)⁻¹‖)
  have hb (b) : Control ν (order m l a) (f b)
      (1.6*10^6*exp (drift l a)*(ranks l a:ℝ)^(3/2:ℝ)) := by
    cases b
    · exact hi.bound s
    · exact hg.bound s
  have hf : AEStronglyMeasurable (extreme ∘ W a) ν :=
    (hb true).finite.aestronglyMeasurable.sup (hb false).finite.aestronglyMeasurable
  refine (s.maximum le_rfl (by simp) (by positivity) hb hf ?_).relax ?_
  · filter_upwards with x
    rcases le_total ‖W a x‖ ‖(W a x)⁻¹‖ with hx|hx
    · exact ⟨false,by simp [f,extreme,max_eq_right hx]⟩
    exact ⟨true,by simp [f,extreme,max_eq_left hx]⟩
  unfold momentBound
  linarith only [show 0 ≤ exp (drift l a)*(ranks l a:ℝ)^(3/2:ℝ) by positivity]

lemma Law.second (H : Law ν W l) (hl : 0 ≤ l) (ha : a ≠ 0)
    (hm : 10^18*(ranks l a:ℝ)^2 ≤ m) :
    Integrable (fun y => ‖extreme (W a y)‖^2) ν ∧
    (∫ y, ‖extreme (W a y)‖^2 ∂ν) ≤ (momentBound l a)^2 := by
  have hp := (scale_at hl hm).order
  exact ((H.estimate hl ha hm).restrict (show 2 ≤ order m l a by omega)).power (by decide)

def kernelPrice (l r : ℝ) : ℝ :=
  4*10^12 * exp (3.1*r^3) * (33*r^2)^3 * l

lemma Narrow.moment (ha : Narrow l h r a) (hh : 0 < h) (hc : l*h^3 = 1) :
    (momentBound l a)^2 ≤ kernelPrice l r := by
  rw [momentBound,mul_pow,mul_pow,← Real.rpow_mul_natCast (by positivity),
    show (3/2:ℝ)*(↑(2:ℕ):ℝ) = (↑(3:ℕ):ℝ) by norm_num,Real.rpow_natCast,
    pow_two (exp _),← Real.exp_add]
  have he := Real.exp_le_exp.mpr
    (show drift l a + drift l a ≤ 3.1*r^3 by linarith only [ha.drift_bound])
  have hr := pow_le_pow_left₀ (Nat.cast_nonneg _) ha.rank_bound 3
  apply (mul_le_mul (mul_le_mul_of_nonneg_left he
    (sq_nonneg ((2:ℝ)*10^6))) hr (by positivity) (by positivity)).trans_eq
  unfold kernelPrice
  rw [div_pow,show l = 1/h^3 by apply (eq_div_iff (by positivity)).mpr; exact hc]
  ring

def kernelMean (ν : Measure Ω) (W : ℂ → Ω → Operator m) (p : ℂ × ℂ) :=
  ∫ y, normalized ((W p.1 y)⁻¹ * W p.2 y) ∂ν

lemma Law.pair (H : Law ν W l) {b : ℂ} (hl : 0 < l) (hh : 0 < h) (hc : l*h^3 = 1)
    (hm : 0 < m) (ha : a ≠ 0) (hb : b ≠ 0)
    (ha' : 10^18*(ranks l a:ℝ)^2 ≤ m) (hb' : 10^18*(ranks l b:ℝ)^2 ≤ m)
    (hpa : Narrow l h r a) (hpb : Narrow l h r b) :
    ‖kernelMean ν W (a,b)‖ ≤ kernelPrice l r := by
  obtain ⟨hi,he⟩ := H.second hl.le ha ha'
  obtain ⟨hj,hf⟩ := H.second hl.le hb hb'
  unfold kernelMean
  apply (norm_integral_le_of_norm_le ((hi.add hj).div_const 2)
    (Filter.Eventually.of_forall (fun _ => product_le _ _ hm))).trans
  simp only [Pi.add_apply,integral_div,integral_add hi hj]
  linarith only [he.trans (hpa.moment hh hc),hf.trans (hpb.moment hh hc)]

end Kpz.Profile.UniformColour.Certificate.Square

