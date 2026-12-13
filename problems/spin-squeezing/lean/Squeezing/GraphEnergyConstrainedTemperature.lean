module

public import Squeezing.GraphEnergyConstrainedGraph
public import Squeezing.GraphEnergyMeanCrossing

@[expose] public section

/-!
# Finite-volume energy matching with prescribed binomial charge probabilities
-/

noncomputable section
namespace Squeezing.GraphEnergy.Constrained
open ChainOperators GuardHilbert HybridCasimir HybridGibbs Conjecture Thermal MeanField
  Mixed MixedNoise Velocity.Pointer SpinTraces OAT RotationSpectrum
open scoped InnerProductSpace

open ChargeLimit (avg)
open Finset

variable {N : ℕ} {w : Magnet N} {H σ : Op N} {β p : ℝ}

open GibbsSymmetry

variable (f : w.Frame) (hq : w.Q = jz N)
include hq

theorem energy_eq (β : ℝ) :
    mean (ensemble f β) w.H = ∑ i, weight f β i * f.E i := by
  rw [means f hq]
  exact sum_congr rfl fun i _ => congrArg (weight f β i * ·)
    (level_expval _ _ _ (f.B.norm_eq_one i) (f.hE i))

theorem energy_continuous : Continuous (fun β => mean (ensemble f β) w.H) := by
  simp_rw [energy_eq f hq,weight_eq f hq]
  apply continuous_finsetSum
  intro i _
  have hh : Continuous (fun β => blockZ f β (f.charge i)) := by
    unfold blockZ
    apply continuous_finsetSum
    intro j _
    split_ifs <;> fun_prop
  exact ((Continuous.div (by fun_prop) hh (fun β => (blockZ_pos f β i).ne')).mul
    continuous_const)

theorem energy_antitone : Antitone (fun β => mean (ensemble f β) w.H) := by
  intro a b hab
  rcases hab.eq_or_lt with rfl|ht
  · exact le_rfl
  have ha := variational f hq a (density f b) (charge f hq b)
  have hb := variational f hq b (density f a) (charge f hq a)
  rw [identity f hq] at ha hb
  apply le_of_mul_le_mul_left _ (sub_pos.mpr ht)
  linarith only [ha,hb]

theorem weight_zero (i : f.ι) : weight f 0 i = ((2:ℝ)^N)⁻¹ := by
  have hh : mass N (f.charge i) = blockZ f 0 (f.charge i)/(2:ℝ)^N := by
    rw [mass,←charge_law f hq]
    simp [blockZ]
  rw [weight_eq f hq,hh,neg_zero,zero_mul,Real.exp_zero,one_mul]
  have hp := blockZ_pos f 0 i
  field_simp

theorem mean_zero (A : Op N) :
    mean (ensemble f 0) A = mean (Mixed.state N 0 0) A := by
  rw [means f hq,←base_zero w.H w.hH,base,Ward.root_sq w.hH,Complex.ofReal_zero,
    neg_zero,zero_smul ℂ w.H,NormedSpace.exp_zero,trace_identity,mean,scalar_mul,one_mul,
    trace_smul,Ward.trace_basis _ f.B,
    show ((2:ℂ)^N)⁻¹ = (((2:ℝ)^N)⁻¹:ℝ) by push_cast; rfl]
  simp only [weight_zero f hq,←mul_sum,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero,Complex.re_sum,expval]

omit hq in
private theorem entropy_term {x y : ℝ} :
    0 ≤ (Real.exp x-Real.exp y)*(x-y) := by
  rcases le_total x y with h|h
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (Real.exp_le_exp.mpr h))
      (sub_nonpos.mpr h)
  exact mul_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr h)) (sub_nonneg.mpr h)

theorem energy_rigidity {a b : ℝ} (he : mean (ensemble f a) w.H = mean (ensemble f b) w.H)
    (hab : a ≠ b) (t : ℝ) : mean (ensemble f a) w.H = mean (ensemble f t) w.H := by
  let g := fun q => potential f a q - potential f b q
  have hh (s : ℝ) : ∑ i, weight f s i*(energy f a i-energy f b i) =
      (b-a)*mean (ensemble f s) w.H + avg N g := by
    rw [energy_eq f hq,←weighted f hq s g,mul_sum,←sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    unfold energy g
    ring
  have hz : ∑ i, (weight f a i-weight f b i)*(energy f a i-energy f b i) = 0 := by
    simp only [sub_mul,sum_sub_distrib,hh,he,sub_self]
  have hi (i : f.ι) : energy f a i = energy f b i := by
    have hv := (sum_eq_zero_iff_of_nonneg (fun i _ => entropy_term
      (x:=energy f a i) (y:=energy f b i))).mp hz i (mem_univ _)
    exact (mul_eq_zero.mp hv).elim (fun h => Real.exp_injective (sub_eq_zero.mp h))
      (fun h => sub_eq_zero.mp h)
  have ha := hh a
  have ht := hh t
  simp only [hi,sub_self,mul_zero,sum_const_zero] at ha ht
  apply mul_left_cancel₀ (sub_ne_zero.mpr (Ne.symm hab))
  linarith only [ha,ht]

theorem crossing {e : ℝ} (hot : e < mean (Mixed.state N 0 0) w.H)
    (d : Density σ) (h : FixedCharge σ) (trial : mean σ w.H < e) :
    ∃! β, 0 < β ∧ mean (ensemble f β) w.H = e := by
  rw [←mean_zero f hq] at hot
  have hs := variational f hq 0 d h
  rw [zero_mul,sub_zero] at hs
  let B := (pressure f 0-d.entropy+1)/(e-mean σ w.H)
  have hB : 0 < B := div_pos (add_pos_of_nonneg_of_pos (sub_nonneg.mpr hs) one_pos)
    (sub_pos.mpr trial)
  have hc : mean (ensemble f B) w.H < e := by
    have hv := variational f hq B d h
    rw [identity f hq] at hv
    have hu := variational f hq 0 (density f B) (charge f hq B)
    have he : B*(e-mean σ w.H) = pressure f 0-d.entropy+1 :=
      div_mul_cancel₀ _ (sub_pos.mpr trial).ne'
    apply lt_of_mul_lt_mul_left _ hB.le
    linarith only [hv,hu,he]
  obtain ⟨β,hβ,he⟩ := intermediate_value_Ioo' hB.le (energy_continuous f hq).continuousOn
    (show e ∈ Set.Ioo _ _ from ⟨hc,hot⟩)
  refine ⟨β,⟨hβ.1,he⟩,fun a ha => ?_⟩
  by_contra hne
  have hh := energy_rigidity f hq (ha.2.trans he.symm) hne 0
  exact hot.ne (ha.2.symm.trans hh)

omit hq

variable {T U : Mat N} {J : ℝ}

theorem graph_crossing (f : (graph T U).Frame) (ht : ∀ i, T i i = 0) (hu : ∀ i, U i i = 0)
    (hr : ∀ i, ∑ j, T i j = J) (hn : 0 < N) (hJ : 0 < J)
    (h₀ : p ≠ 0) (h₁ : |p| < 1) :
    ∃! β, 0 < β ∧ mean (ensemble f β) (graph T U).H =
      mean (Mixed.state N p 0) (graph T U).H := by
  refine crossing f rfl ?_ (DiffuseSpin.product_density N zero_le_one (le_refl _))
    (product_charge N 1) ?_
  · rw [product_energy ht hu hr,product_energy ht hu hr]
    have hN : (0:ℝ) < N := by exact_mod_cast hn
    linarith only [mul_pos (mul_pos hN hJ) (sq_pos_of_ne_zero h₀)]
  · rw [product_energy ht hu hr,product_energy ht hu hr]
    have hN : (0:ℝ) < N := by exact_mod_cast hn
    have hp : p^2 < 1 := by simpa only [sq_abs,one_pow] using
      (sq_lt_sq₀ (abs_nonneg p) zero_le_one).mpr h₁
    linarith only [mul_lt_mul_of_pos_left hp (mul_pos hN hJ)]

def matchTemp (f : w.Frame) (p : ℝ) :=
  Classical.epsilon (fun β => 0 < β ∧ mean (ensemble f β) w.H = mean (Mixed.state N p 0) w.H)

theorem matchTemp_spec (f : (graph T U).Frame) (ht : ∀ i, T i i = 0)
    (hu : ∀ i, U i i = 0) (hr : ∀ i, ∑ j, T i j = J) (hn : 0 < N) (hJ : 0 < J)
    (h₀ : p ≠ 0) (h₁ : |p| < 1) :
    0 < matchTemp f p ∧ mean (ensemble f (matchTemp f p)) (graph T U).H =
      mean (Mixed.state N p 0) (graph T U).H :=
  Classical.epsilon_spec (graph_crossing f ht hu hr hn hJ h₀ h₁).exists


end Squeezing.GraphEnergy.Constrained
