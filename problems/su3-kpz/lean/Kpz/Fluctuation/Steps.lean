import Kpz.Fluctuation.RealField

/-!
# Linear probes of the limiting field

A list of prefixes describes a step function, with the same
base point for all its pulses. The associated random variable
is real. Its exponential is the limiting product of the waves.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.CurrentBound Kpz.Rows Kpz.Yangian
open scoped Kronecker Matrix.Norms.L2Operator ComplexConjugate

namespace Kpz.Fluctuation

variable {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] {d : ℕ} [NeZero d]


open Kpz.Profile Kpz.Profile.Scatter

open Kpz.Setting Kpz.Experiment Filter Topology
open Kpz.Singlet (expI)
open scoped InnerProductSpace

variable {k n : ℕ} {L R : ℕ → ℕ}

open Kpz.Transport Kpz.Fibre Kpz.Profile.Cut Kpz.ZeroMomentum

variable {q : Mat (Fin d)} {b : ℕ → ℤ} {t : ℝ} {X Y : ℕ → Hs d}

open UniformSpace

open Kpz.ModeExclusion.Quantum

variable {Z : ℕ → Hs d} {F : Window d L}

variable {A B : Operator d}

open MeasureTheory WeakDual
open scoped IsMulCommutative ENNReal CompactlySupported

variable {V : Space d ≃ₗᵢ[ℂ] Space d}

variable {M : ℕ → ℕ} (hb : Located b) (hL : Sized L)

lemma phase_add (v w : Space d) :
    phase (v+w) =ᵐ[fieldLaw d] fun ω => phase v ω * phase w ω := by
  filter_upwards [Lp.coeFn_add (random d v) (random d w)] with ω he
  simp only [phase,map_add,he,Pi.add_apply,mul_add,Complex.exp_add]

lemma phase_zero (d : ℕ) [NeZero d] :
    phase (0 : Space d) =ᵐ[fieldLaw d] fun _ => 1 := by
  filter_upwards with ω
  simp [phase]

lemma RealVector.add {v w : Space d} (hv : RealVector v) (hw : RealVector w) :
    RealVector (v+w) := by
  filter_upwards [hv,hw,Lp.coeFn_add (random d v) (random d w)] with ω h₁ h₂ he
  rw [map_add,he,Pi.add_apply,Complex.add_im,h₁,h₂,add_zero]

lemma realVector_zero : RealVector (0 : Space d) := by simp [RealVector]

lemma real_smul_im (t : ℝ) (z : ℂ) (hz : z.im = 0) : ((t:ℂ) • z).im = 0 := by
  simp [smul_eq_mul,Complex.mul_im,hz]

lemma RealVector.smul {v : Space d} (hv : RealVector v) (t : ℝ) :
    RealVector ((t:ℂ) • v) := by
  filter_upwards [hv,Lp.coeFn_smul (t:ℂ) (random d v)] with ω hw he
  rw [map_smul,he]
  exact real_smul_im t _ hw

lemma integral_test (x : TestSeq d) :
    ∫ ω, asFunction x ω ∂fieldLaw d = ⟪unitVec d,realize d x⟫_ℂ := by
  have h := integral_symbol (⟨multiplier x,test_observable x⟩ : observables d)
  exact h.trans (congrArg (fun v => ⟪unitVec d,v⟫_ℂ) (multiplier_vacuum x))

lemma integral_basic (hF : Basic F) :
    Tendsto (fun N => ntr (F N)) atTop
      (𝓝 (∫ ω, asFunction (basicTest hb hL hF) ω ∂fieldLaw d)) := by
  rw [integral_test]
  refine (test_one.strong.vec_inner (istest (basicTest hb hL hF)).strong).congr fun N => ?_
  rw [basicTest_val,← Kpz.TraceState.setting_emb_one (b N) (L N),inner_emb,
    conjTranspose_one,one_mul]
  simp [ntr,Cfg]

namespace Pulse

def sumField (l : List (Pulse d L)) := (l.map (linear hb)).sum

lemma sumField_nil : sumField hb ([] : List (Pulse d L)) = 0 := rfl

lemma sumField_cons (p : Pulse d L) (l : List (Pulse d L)) :
    sumField hb (p::l) = linear hb p + sumField hb l := by simp [sumField]

lemma sumField_append (l m : List (Pulse d L)) :
    sumField hb (l++m) = sumField hb l + sumField hb m := by simp [sumField]

omit [NeZero d] in
lemma basic_act (p : Pulse d L) : Basic p.act := by
  unfold act
  simpa only [one_div] using Basic.spin p.fits ⟨_,p.scales⟩ p.herm p.centered 1

omit [NeZero d] in
lemma basic_product (l : List (Pulse d L)) : Basic (product l) := by
  induction l with
  | nil => exact Basic.one
  | cons p l ih =>
    unfold product
    simpa only [product,List.map_cons,List.prod_cons] using p.basic_act.mul ih

omit [NeZero d] in
lemma product_cons (p : Pulse d L) (l : List (Pulse d L)) (N : ℕ) :
    product (p::l) N = p.act N * product l N := by simp [product]

lemma test_cons (p : Pulse d L) (l : List (Pulse d L)) :
    basicTest hb hL (basic_product (p::l)) =
      times (spinTest hb hL p 1) (basicTest hb hL (basic_product l)) := by
  apply Subtype.ext
  funext N
  rw [times_val,basicTest_val,basicTest_val,spinTest_val,product_emb,product_cons,one_div,act]

theorem phase_sum (l : List (Pulse d L)) : phase (sumField hb l) =ᵐ[fieldLaw d]
    asFunction (basicTest hb hL (basic_product l)) := by
  induction l with
  | nil =>
    rw [sumField_nil]
    have h : basicTest hb hL (basic_product ([] : List (Pulse d L))) = vacuum d :=
      basicTest_one hb hL d
    rw [h,asFunction_one]
    exact phase_zero d
  | cons p l ih =>
    rw [sumField_cons,test_cons,asFunction_mul]
    filter_upwards [phase_add (linear hb p) (sumField hb l),exp_linear hb hL p,ih]
      with ω h₁ h₂ h₃
    rw [h₁,h₂,h₃]
    rfl

include hL in
lemma real_sum (l : List (Pulse d L)) : RealVector (sumField hb l) := by
  induction l with
  | nil => rw [sumField_nil]; exact realVector_zero
  | cons p l ih =>
    rw [sumField_cons]
    exact (real_linear hb hL p).add ih

theorem sum_characteristic (l : List (Pulse d L)) {a : ℝ}
    (ha : Tendsto (scale L) atTop (𝓝 a)) :
    ∫ ω, phase (sumField hb l) ω ∂fieldLaw d = Complex.exp (-(variance l a)/2) := by
  have h : Sized L := ⟨_,ha⟩
  exact (integral_congr_ae (phase_sum hb h l)).trans
    (tendsto_nhds_unique (integral_basic hb h (basic_product l)) (characteristic l ha))

end Pulse

end Kpz.Fluctuation
