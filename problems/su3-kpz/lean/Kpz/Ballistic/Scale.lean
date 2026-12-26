import Kpz.Ballistic.Persistent

/-!
# Blocks used to pass to the spectral limit

We use the same central block of length r⁴ as in the estimate
for the integrated current. Its distance from the endpoints grows
faster than r, and the total number of sites is at most 25 r⁴.
-/

noncomputable section

open Matrix Finset Filter Kpz.Lax Kpz.LaxFamily Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.ThermalState
open Kpz.ThermalState.Block Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.ThermalCurrent
open scoped Matrix.Norms.L2Operator Topology InnerProductSpace ComplexConjugate Kronecker

namespace Kpz.Ballistic

variable {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] {d m n : ℕ} [NeZero d]
open Kpz.ThermalDefect Kpz.Yangian
variable {η : Bond d} {β : ℝ} {ψ q : One d} {X E : Term α d} {b : Bool}
variable {R : Gate α d} {Q P : Matrix α α ℂ}
open Kpz.ThermalOrder Kpz.Singlet

def radius (r : ℕ) := r^4+4*r+4

def volume (r : ℕ) := edges (radius r)

def blockCurrent (η : Bond d) (q : One d) (r : ℕ) :=
  window η q (volume r) (radius r+1) (r^4)

lemma volume_le {r : ℕ} (hr : 1 ≤ r) : (volume r+1:ℕ) ≤ 25*r^4 := by
  have : r ≤ r^4 := Nat.le_self_pow (by decide) r
  unfold volume radius edges
  omega

lemma root_volume {r : ℕ} (hr : 1 ≤ r) : Real.sqrt (volume r+1:ℕ) ≤ 5*(r:ℝ)^2 := by
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  rw [show (5*(r:ℝ)^2)^2 = 25*(r:ℝ)^4 by ring]
  exact_mod_cast volume_le hr

omit [Nonempty α] in
lemma drift_local (η : Bond d) (q : One d) (X : Term α d) {t : ℝ} (_ht : 0 ≤ t) :
    ∀ᶠ r : ℕ in atTop, ∀ s : ℝ, 0 ≤ s → s ≤ t →
      ‖endAction X (volume r)
        (drift (η.HZ 0 (volume r+1)) (blockCurrent η q r) s)‖ ≤ 1 := by
  obtain ⟨k,hk,h⟩ := window_local η q X
  let c := 2*‖X‖*‖η.jcur2 q‖*Real.exp (k*t)*t
  have hz := ((tendsto_pow_const_mul_const_pow_of_lt_one 4
    (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)).const_mul c).eventually_le_const
    (show c * 0 < 1 by simp)
  filter_upwards [hz] with r hr s hs hst
  rw [drift_map]
  have h₁ := intervalIntegral.norm_integral_le_of_norm_le_const (a:=0) (b:=s)
    (f:=fun u => endAction X (volume r) (evo (η.HZ 0 (volume r+1)) u (blockCurrent η q r)))
    (C:=((r^4:ℕ):ℝ)*(2*‖X‖*(‖η.jcur2 q‖*(1/2:ℝ)^r*Real.exp (k*t)))) fun u hu => by
      rw [Set.uIoc_of_le hs] at hu
      refine (h (volume r) (radius r+1) (r^4) r (by unfold radius; omega)
        (by unfold volume edges radius; omega) u hu.1.le).trans ?_
      have hut := hu.2.trans hst
      gcongr
  rw [sub_zero,abs_of_nonneg hs] at h₁
  refine h₁.trans ((mul_le_mul_of_nonneg_left hst (by positivity)).trans ?_)
  refine le_trans (le_of_eq ?_) hr
  dsimp only [c]
  push_cast
  ring

namespace Jet
variable (J : Jet η R)

lemma initial_bound (hp : J.Symmetry P ψ) (hq : J.Symmetry Q q) (hs : J.Sufficient ψ Q) (β : ℝ) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ r : ℕ in atTop,
      (r:ℝ)^4 * ‖J.response β P ψ Q q (volume r)‖ ≤
        ‖J.currentPair β P ψ (volume r) (blockCurrent η q r)‖ + B * (r:ℝ)^2 := by
  obtain ⟨C,D,ρ,hC,hD,hρ,hρ',h⟩ := J.window_overlap hp hq hs β
  have hz := ((tendsto_pow_const_mul_const_pow_of_lt_one 8 hρ.le hρ').const_mul (25*D)).eventually_le_const
    (show 25*D * 0 < 1 by simp)
  refine ⟨10*C+1,by positivity,?_⟩
  filter_upwards [hz,eventually_ge_atTop 1] with r hr hr'
  have h₁ := h (volume r) (radius r+1) (r^4) r (by unfold radius; omega)
    (by unfold volume edges radius; omega)
  have hv : ((volume r+1:ℕ):ℝ) ≤ 25*(r:ℝ)^4 := by exact_mod_cast volume_le hr'
  have hm : (r:ℝ)^4 * (D*ρ^r*(volume r+1:ℕ)) ≤ (r:ℝ)^2 := by
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hv (by positivity))
      (by positivity)).trans ?_
    have hr₁ : 1 ≤ (r:ℝ) := by exact_mod_cast hr'
    exact le_trans (le_of_eq (by ring)) (hr.trans (one_le_pow₀ hr₁))
  let z := J.currentPair β P ψ (volume r) (blockCurrent η q r)
  let y := J.response β P ψ Q q (volume r)
  have he := norm_le_norm_sub_add (((r^4:ℕ):ℂ)*y) (-z)
  rw [norm_mul,Complex.norm_natCast,sub_neg_eq_add,add_comm _ z,norm_neg,Nat.cast_pow] at he
  refine he.trans ?_
  rw [add_comm]
  refine add_le_add le_rfl (h₁.trans ?_)
  rw [Nat.cast_pow]
  refine (add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (root_volume hr') hC.le) (by norm_num)) hm).trans_eq ?_
  ring

end Jet

end Kpz.Ballistic
