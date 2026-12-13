module

public import Squeezing.LayerSpectralBound
public import Squeezing.SpectrumGibbs

@[expose] public section

/-!
# Spectral response at all sub-square-root observation times

The limiting response reads the coefficient of the measured charge
in the Hamiltonian. It can differ from the coefficient obtained by
integrating out the hidden spins. The same limit holds for the raw
second moment of the velocity, without the transition strength.
-/

noncomputable section
namespace Squeezing.Layer.Thermal

open Filter RotationSpectrum
open scoped Topology

variable {n : ℕ} {κ β α J m r c C : ℝ} {A U : ℕ → ℝ}

theorem shift : Tendsto (fun n : ℕ => n+1) atTop atTop :=
  tendsto_atTop_mono (fun n => Nat.le_succ n) tendsto_id

def scale : Scale where
  step n := step (n+1)
  pos n := step_pos (Nat.succ_pos n)
  small := step_zero.comp shift

theorem convergence {f g e : ℕ → ℝ} {x : ℝ} (hg : Tendsto g atTop (𝓝 x))
    (he : Tendsto e atTop (𝓝 0)) (h : ∀ᶠ n in atTop, |f n-g n| ≤ e n) :
    Tendsto f atTop (𝓝 x) := by
  have ht : Tendsto (fun n => f n-g n) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he
      (Eventually.of_forall fun _ => abs_nonneg _) h
  simpa using ht.add hg

theorem weighted_sq {ι : Type*} [Fintype ι] (w f : ι → ℝ) :
    |∑ i, w i*f i^2| ≤ Real.sqrt ((∑ i, |w i|) * ∑ i, |w i| * |f i|^4) := by
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Real.le_sqrt_of_sq_le
  have ht := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun i => Real.sqrt |w i|) (fun i => Real.sqrt |w i| * |f i|^2)
  simp only [←mul_assoc,←sq,mul_pow,Real.sq_sqrt (abs_nonneg _)] at ht
  simpa only [abs_mul,abs_pow,show (4:ℕ)=2*2 from rfl,pow_mul] using ht

namespace Form

variable (F : Form)

abbrev family (J κ m : ℝ) (ha : ∀ n, 0 < A n) (hr : 0 < r) (n : ℕ) :
    Gibbs r (scale.step n) :=
  F.data (Nat.succ_pos n) J κ m (ha (n+1)) hr

theorem error_limit (ho : Ordered (β*J) m) (κ r c C : ℝ) (hβ : 0 < β)
    (hA : Tendsto A atTop (𝓝 β)) (hU : Tendsto U atTop (𝓝 0)) :
    Tendsto (fun n => F.spectralError (n+1) J κ m r c C (A (n+1)) (U n))
      atTop (𝓝 0) := by
  have hs : Tendsto (fun n => step (n+1)) atTop (𝓝 0) := step_zero.comp shift
  have hd := (F.defect_limit ho κ hβ hA).comp shift
  have h := ((((hU.div_const 2).pow 2).mul_const r).add (hs.const_mul (r^2))).mul_const
    (F.gapBound m r c C)
  simpa [spectralError,Function.comp_def] using!
    h.add (((hs.div_const (m^2)).mul_const (F.cap c C (F.speed C r))).add
      ((((hA.comp shift).div_const r).mul_const F.a).mul hd))

theorem power_limit (ho : Ordered (β*J) m) (κ : ℝ) (hβ : 0 < β)
    (ha : ∀ n, 0 < A n) (hA : Tendsto A atTop (𝓝 β)) (hr : 0 < r)
    (hU : Tendsto U atTop (𝓝 0)) :
    Tendsto (fun n => (F.family J κ m ha hr n).law.power (U n)) atTop (𝓝 (β/r*F.a)) := by
  apply convergence (((hA.comp shift).div_const r).mul_const F.a)
    (F.error_limit ho κ r (β/2) (2*β) hβ hA hU)
  filter_upwards [shift.eventually (temperature_band hβ hA)] with n hn
  exact F.power_bound (Nat.succ_pos n) J κ ho.radius (half_pos hβ) hn.1 hn.2 hr (U n)

theorem total_limit (ho : Ordered (β*J) m) (κ : ℝ) (hβ : 0 < β)
    (ha : ∀ n, 0 < A n) (hA : Tendsto A atTop (𝓝 β)) (hr : 0 < r) :
    Tendsto (fun n => (F.family J κ m ha hr n).law.total) atTop (𝓝 (β/r*F.a)) := by
  simpa only [Law.power,Law.total,zero_mul,zero_div,Real.sinc_zero,one_pow,mul_one] using!
    F.power_limit ho κ hβ ha hA hr (U:=fun _ => 0) tendsto_const_nhds

theorem velocity_error (hn : 0 < n) (J κ : ℝ) (hm : 0 < m) (hc : 0 < c)
    (hl : c ≤ α) (hu : α ≤ C) (hr : 0 < r) :
    |F.avg n J κ α (fun i => F.forward α r i^2) -
      directed (F.data hn J κ m (hc.trans_le hl) hr) (fun x => x^2)| ≤
    Real.sqrt (F.defect n J κ m α * ((1+ceiling m)*F.cap c C (F.speed C r))) := by
  let w := fun i => F.probability n J κ α i*(1-outgoing m i)
  have he (i : Joint n) : |w i| = F.probability n J κ α i * |outgoing m i-1| := by
    unfold w
    rw [abs_mul,abs_of_pos (F.probability_pos _ _ _ _ _),abs_sub_comm]
  have hb := F.avg_bound hn J κ hc hl hu (F.speed_nonneg C r)
    (fun i => (F.speed_bound hn (hc.trans_le hl) hu hr i).1) 4 (by decide)
  rw [directed_eq,←avg_sub]
  have h₁ : F.avg n J κ α (fun i => F.forward α r i^2 - outgoing m i*F.forward α r i^2) =
      ∑ i, w i*F.forward α r i^2 := by
    apply Finset.sum_congr rfl
    intro i _
    unfold w
    ring
  rw [h₁]
  apply (weighted_sq w (F.forward α r)).trans
  apply Real.sqrt_le_sqrt
  simp_rw [he]
  apply mul_le_mul_of_nonneg_left _ (F.defect_nonneg _ _ _ _ _)
  apply le_trans _ (mul_le_mul_of_nonneg_left hb (by have := ceiling_pos hm; positivity))
  rw [avg,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have h : |outgoing m i-1| ≤ 1+ceiling m := by
    obtain ⟨h₁,h₂,_⟩ := intensity_bounds hn hm i
    rw [abs_le]
    constructor <;> linarith
  rw [←mul_assoc,mul_comm (1+ceiling m)]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left h (F.probability_pos _ _ _ _ _).le) (by positivity)

theorem velocity_limit (ho : Ordered (β*J) m) (κ : ℝ) (hβ : 0 < β)
    (ha : ∀ n, 0 < A n) (hA : Tendsto A atTop (𝓝 β)) (hr : 0 < r) :
    Tendsto (fun n => F.avg (n+1) J κ (A (n+1))
      (fun i => F.forward (A (n+1)) r i^2)) atTop (𝓝 (β/r*F.a/r)) := by
  have hd := (((F.defect_limit ho κ hβ hA).comp shift).mul_const
    ((1+ceiling m)*F.cap (β/2) (2*β) (F.speed (2*β) r))).sqrt
  rw [zero_mul,Real.sqrt_zero] at hd
  apply convergence ((F.total_limit ho κ hβ ha hA hr).div_const r) hd
  filter_upwards [shift.eventually (temperature_band hβ hA)] with n hn
  rw [total_eq,mul_div_cancel_left₀ _ hr.ne']
  exact F.velocity_error (Nat.succ_pos n) J κ ho.radius (half_pos hβ) hn.1 hn.2 hr

end Form
end Squeezing.Layer.Thermal
