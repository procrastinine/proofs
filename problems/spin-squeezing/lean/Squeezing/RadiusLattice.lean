module

public import Squeezing.RadiusTorus
public import Squeezing.RadiusLaw

@[expose] public section

/-!
# Polynomial squeezing times for products of triangular lattice profiles
-/

noncomputable section
namespace Squeezing.Radius
open ChainOperators SpinTraces OAT HybridCasimir GuardHilbert GraphEnergy
open Conjecture Exchange CollectiveTraces QuarticThermal
open scoped InnerProductSpace

variable {N : ℕ} {A B W : Mat N} {d F K Δ : ℝ} {S : Single}

open Filter MixedNoise
open scoped Topology

namespace Lattice
open GraphEnergy.Torus (Point point_card)

variable {D a r w : ℕ}

def size (D a i : ℕ) := ((i+2)^a)^D

def label (D a i : ℕ) : Fin (size D a i) ≃ Point D ((i+2)^a) :=
  Fintype.equivOfCardEq (by rw [Fintype.card_fin,point_card]; rfl)

def averages (D a r i : ℕ) : Mat (size D a i) :=
  cubeAverage (label D a i) ((i+2)^r)

def base (D i : ℕ) : ℝ := ((i:ℝ)+2)^D

def clock (D w i : ℕ) := base D i ^ w

def bound (D r i : ℕ) := (base D i ^ r)⁻¹

def bonds (D a r i : ℕ) := profile (averages D a r i) 1

theorem size_eq (D a i : ℕ) : (size D a i:ℝ) = base D i ^ a := by
  rw [size,base]
  push_cast
  rw [←pow_mul,←pow_mul,Nat.mul_comm a D]

theorem averages_bound (D : ℕ) (hr : r ≤ a) (i : ℕ) :
    Averages (averages D a r i) (bound D r i) := by
  have h := cube_averages (label D a i) (show 0 < (i+2)^r by positivity)
    (Nat.pow_le_pow_right (show 0 < i+2 by omega) hr)
  rw [averages,bound,base,←pow_mul,Nat.mul_comm D r,pow_mul]
  push_cast at h
  exact h

theorem range_bound (D a r i : ℕ) (j k : Fin (size D a i)) (h : bonds D a r i j k ≠ 0)
    (l : Fin D) :
    GraphEnergy.Torus.step ((label D a i j - label D a i k) l) < (i+2)^r :=
  cube_range (label D a i) j k h l

theorem strength (D : ℕ) (hr : r ≤ a) (i : ℕ) (j : Fin (size D a i)) :
    ∑ k, |bonds D a r i j k| = 1 := by
  have ha := averages_bound D hr i
  simp only [bonds,abs_of_nonneg (overlap_nonneg ha _ _),overlap_rows ha]

theorem base_one (D i : ℕ) : 1 ≤ base D i := by
  unfold base
  exact one_le_pow₀ (by linarith only [Nat.cast_nonneg (α:=ℝ) i])

theorem size_top (hd : 0 < D) (ha : 0 < a) : Tendsto (size D a) atTop atTop := by
  apply tendsto_atTop_mono _ tendsto_id
  intro i
  exact (show i ≤ i+2 by omega).trans ((Nat.le_self_pow ha.ne' _).trans
    (Nat.le_self_pow hd.ne' _))

theorem base_top (hd : 0 < D) : Tendsto (base D) atTop atTop := by
  have ht : Tendsto (fun i : ℕ => (i:ℝ)+2) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_right (by norm_num))
      (tendsto_natCast_atTop_atTop (R:=ℝ))
  exact (tendsto_pow_atTop hd.ne').comp ht

theorem clock_top (hd : 0 < D) (hw : 0 < w) : Tendsto (clock D w) atTop atTop :=
  (tendsto_pow_atTop hw.ne').comp (base_top hd)

theorem power_window {x : ℝ} (hx : 1 ≤ x) (hs : a + 3*w < 2*r) :
    x^a * ((x^r)⁻¹)^2 * (1+|x^w|)^3 ≤ 8/x := by
  have hp := zero_lt_one.trans_le hx
  have hg := one_le_pow₀ (n:=w) hx
  rw [abs_of_pos (by positivity : 0 < x^w)]
  have h : 1+x^w ≤ 2*x^w := by linarith only [hg]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h 3)
    (by positivity : 0 ≤ x^a * ((x^r)⁻¹)^2)).trans ?_
  have he : x^a * (x^w)^3 * x ≤ (x^r)^2 := by
    rw [←pow_mul,←pow_add,←pow_succ,←pow_mul]
    exact pow_le_pow_right₀ hx (by rw [Nat.mul_comm w 3,Nat.mul_comm r 2]; omega)
  rw [mul_pow,inv_pow]
  rw [←div_eq_mul_inv,div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) hp]
  linarith only [he]

theorem window_top (hd : 0 < D) (hs : a + 3*w < 2*r) :
    Tendsto (fun i => window (size D a i) (bound D r i) (clock D w i)) atTop (𝓝 0) := by
  apply squeeze_zero _ _ ((base_top hd).const_div_atTop 8)
  · intro i
    unfold window
    positivity
  intro i
  rw [window,size_eq]
  exact power_window (base_one D i) hs

/-- The box side is `(i+2)^r`, the system side is `(i+2)^a` and
the observation time is `(i+2)^(D*w)`. -/
theorem run (hd : 0 < D) (hw : 0 < w) (hr : r ≤ a) (hs : a + 3*w < 2*r)
    (hΔ : Δ < 1) :
    Run (averages D a r) (fun _ => 1) (bound D r) (clock D w) Δ (stiffness Δ) :=
  ⟨size_top hd (by omega),Eventually.of_forall (averages_bound D hr),
    Eventually.of_forall (fun _ => identity_mixer _ hΔ),clock_top hd hw,window_top hd hs⟩

theorem squeezing (hd : 0 < D) (hw : 0 < w) (hr : r ≤ a) (hs : a + 3*w < 2*r)
    (hΔ : Δ < 1) :
    Vanishing (fun i => GraphCost.quench (H (bonds D a r i) Δ) (clock D w i)) ∧
    Tendsto (fun i => clock D w i ^ 2 *
      Mixed.cost (GraphCost.quench (H (bonds D a r i) Δ) (clock D w i)))
      atTop (𝓝 (4/(1-Δ)^2)) := (run hd hw hr hs hΔ).law

theorem subextensive (hr : r < a) :
    Tendsto (fun i : ℕ => ((i:ℝ)+2)^r / ((i:ℝ)+2)^a) atTop (𝓝 0) := by
  have ht : Tendsto (fun i : ℕ => ((i:ℝ)+2)) atTop atTop := by
    exact tendsto_atTop_mono (fun _ => le_add_of_nonneg_right (by norm_num))
      (tendsto_natCast_atTop_atTop (R:=ℝ))
  apply ((tendsto_pow_atTop (show a-r ≠ 0 by omega)).comp ht).inv_tendsto_atTop.congr'
  refine Eventually.of_forall fun i => ?_
  simp only [Function.comp_apply,Pi.inv_apply]
  rw [eq_div_iff (by positivity : ((i:ℝ)+2)^a ≠ 0)]
  have hp : ((i:ℝ)+2)^a = ((i:ℝ)+2)^(a-r) * ((i:ℝ)+2)^r := by
    rw [←pow_add,Nat.sub_add_cancel hr.le]
  rw [hp,inv_mul_cancel_left₀ (by positivity)]

end Lattice

end Squeezing.Radius
