import Kpz.ThermalCurrent.MarkedInterval
import Kpz.ThermalCurrent.FreePair
import Kpz.ThermalCurrent.MarkedCut

/-!
# Exact series for the physical spin and current pairings

The Gibbs intervals on either side of the bond may grow together.
Their joint limit gives the stationary marked average, with the
right endpoint prescribing the delay in the response.
-/

noncomputable section

open Matrix Kpz.Lax Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.ThermalState
open Kpz.LaxFamily Kpz.ThermalTransport.Auxiliary Kpz.Yangian
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Kronecker

namespace Kpz.ThermalCurrent

variable {α : Type} [Fintype α] [DecidableEq α]
    {N d n : ℕ} {G : LieAlg N} {A : Rep G α} {V : Rep G (Fin d)}

open Kpz.ThermalState.Block

variable [NeZero d] [Nonempty α] {η : Bond d} {β : ℝ}
  {R : Gate α d} {Q : Matrix α α ℂ} {v : Fin N → ℝ}

variable {l m r j : ℕ}

open Filter Topology Kpz.ThermalTransport
open scoped InnerProductSpace

namespace Insertion

variable (O : Insertion d) (η β R Q) (χ : ℝ)

def leftPart (m : Mark) (a : ℤ) := O.early η β R Q m a / (χ:ℂ)

def amplitude (m : Mark) := O.full η β R Q m / (χ:ℂ)

def bound := O.size Q * ‖Q‖ / |χ|

omit [NeZero d] [Nonempty α] in
theorem bound_nonneg : 0 ≤ O.bound Q χ :=
  div_nonneg (mul_nonneg (O.size_nonneg _) (norm_nonneg _)) (abs_nonneg _)

theorem left_bound (m : Mark) (a : ℤ) :
    ‖O.leftPart η β R Q χ m a‖ ≤ O.bound Q χ * (Mark.width m:ℝ)^0 := by
  rw [leftPart, norm_div, Complex.norm_real, Real.norm_eq_abs, pow_zero, mul_one]
  exact div_le_div_of_nonneg_right (O.early_bound _ _ _ _ _ _) (abs_nonneg _)

theorem amplitude_bound (m : Mark) :
    ‖O.amplitude η β R Q χ m‖ ≤ O.bound Q χ * (Mark.width m:ℝ)^0 := by
  rw [amplitude, norm_div, Complex.norm_real, Real.norm_eq_abs, pow_zero, mul_one]
  exact div_le_div_of_nonneg_right (O.full_bound _ _ _ _ _) (abs_nonneg _)

def kernel (L : Law) := L.carrier _ (O.amplitude_bound η β R Q χ)

theorem kernel_bound (L : Law) :
    (∑' m, ‖(O.kernel η β R Q χ L).L m‖) ≤ O.bound Q χ := by
  have h := L.carrier_bound (O.amplitude_bound η β R Q χ)
  rwa [L.widthMoment_zero, mul_one] at h

theorem initial (L : Law) :
    Summable (fun n : ℕ => ‖L.early (O.leftPart η β R Q χ) n‖) ∧
      ∑' n : ℕ, ‖L.early (O.leftPart η β R Q χ) n‖ ≤ O.bound Q χ * L.widthMoment 1 :=
  L.early_nat_bound (O.bound_nonneg Q χ)
    (fun m n _ _ => O.left_bound η β R Q χ m n)

omit [Nonempty α] in
theorem scaled_response (r : ℕ) (m : Mark) (a : ℤ) :
    Mark.response η β (transmission R Q) (O.full η β R Q) (O.early η β R Q) r m a / (χ:ℂ) =
      Mark.response η β (transmission R Q)
        (O.amplitude η β R Q χ) (O.leftPart η β R Q χ) r m a := by
  rcases lt_or_ge a (-(Mark.left m:ℤ)) with h|h
  · rw [Mark.response_before _ _ _ _ _ _ _ _ h, Mark.response_before _ _ _ _ _ _ _ _ h,
      zero_div]
  rcases lt_or_ge a (Mark.endpoint m) with g|g
  · rw [Mark.response_early _ _ _ _ _ _ _ _ h g, Mark.response_early _ _ _ _ _ _ _ _ h g]
    rfl
  · rw [Mark.response_after _ _ _ _ _ _ _ _ g, Mark.response_after _ _ _ _ _ _ _ _ g,
      amplitude]
    ring

variable {η R Q} {a : ℤ} (B : SpinInput η V v A R) (S : Scale (Z η β))

include B in
theorem series (ha : O.allows a) :
    Tendsto (fun t : ℕ => O.test R (A.act v) (t+1) a (edges t+1)
      (freeState η β (edges t+1)) / (χ:ℂ)) atTop
      (𝓝 ((law η β S).early (O.leftPart η β R (A.act v) χ) a +
        (O.kernel η β R (A.act v) χ (law η β S)).signal (tailSpin η β R (A.act v)) a)) := by
  let T := fun (t n : ℕ) => (χ:ℂ)⁻¹ • O.test R (A.act v) (t+1) a n
  have hs := free_signal_limit B.bond B.inv β (transmission R (A.act v)) S T a
    (tendsto_add_atTop_nat 1) tendsto_id (O.bound_nonneg (A.act v) χ)
    (O.bound_nonneg (A.act v) χ) (O.amplitude_bound η β R (A.act v) χ)
    (fun m n _ _ => O.left_bound η β R (A.act v) χ m n) B.bound
  have he : ∀ᶠ t : ℕ in atTop, ∀ m, Mark.left m ≤ t+1 → Mark.right m ≤ t →
      T t (Mark.ambient η β (t+1) t m).len (Mark.ambient η β (t+1) t m).mat =
        Mark.response η β (transmission R (A.act v)) (O.amplitude η β R (A.act v) χ)
          (O.leftPart η β R (A.act v) χ) t m a := by
    filter_upwards [eventually_ge_atTop a.toNat] with t ht m hl hr
    unfold T
    rw [LinearMap.smul_apply, smul_eq_mul, ← div_eq_inv_mul,
      O.ambient B β hl hr ha (by omega), scaled_response]
  refine (hs he).congr' (Eventually.of_forall fun t => ?_)
  change T t (t+1+t+2) (freeState η β (t+1+t+2)) = _
  unfold T
  rw [show t+1+t+2 = edges t+1 by unfold edges; omega, LinearMap.smul_apply,
    smul_eq_mul, ← div_eq_inv_mul]

end Insertion

namespace SpinInput

variable {g : GibbsLimit η β} {q : One d} {C : g.PhysicalCut q}
  (B : SpinInput η V v A R)
  (hC : Realizes R (A.act v) C) (hf : Fresh η β R) (hp : 0 < g.susceptibility q)
  (S : Scale (Z η β))

open Insertion

include B hC hf hp

theorem current_lag (a : ℤ) :
    ⟪g.normalizedCurrent q,g.form.T a C.b⟫_ℂ =
      (law η β S).early ((Insertion.current (η.jcur2 q)).leftPart η β R (A.act v) (g.susceptibility q)) a +
      ((Insertion.current (η.jcur2 q)).kernel η β R (A.act v) (g.susceptibility q) (law η β S)).signal
        (tailSpin η β R (A.act v)) a := by
  have h := hC.free_current hf hp B.bond B.inv B.rot B.sec (A.ntr_act v) a
  have he := (Insertion.current (η.jcur2 q)).series β (g.susceptibility q) B S (a := a) trivial
  exact tendsto_nhds_unique h (he.congr' (Eventually.of_forall fun t => by
    simp only [test,localOp,boxRegister,Nat.cast_add,Nat.cast_one]
    rfl))

theorem spin_lag (a : ℕ) :
    ⟪C.b,g.form.T a C.b⟫_ℂ =
      (law η β S).early (spin.leftPart η β R (A.act v) (g.susceptibility q)) a +
      (spin.kernel η β R (A.act v) (g.susceptibility q) (law η β S)).signal
        (tailSpin η β R (A.act v)) a := by
  have h := hC.free_spin hf hp B.bond B.inv B.rot B.sec (A.ntr_act v) a
  have he := spin.series β (g.susceptibility q) B S (a := a) (Int.natCast_nonneg a)
  exact tendsto_nhds_unique h (he.congr' (Eventually.of_forall fun t => by
    simp only [test,localOp,boxRegister,Nat.cast_add,Nat.cast_one]
    rfl))

end SpinInput

end Kpz.ThermalCurrent
