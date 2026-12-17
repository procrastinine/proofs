import Kpz.ThermalCorrected.VarianceGap
import Kpz.ThermalCorrected.NormStationary

/-!
# Stationary components of a cut observable

A response is a pair of marked series with the same ordinary
transfer. The current mark and the spin mark can use different
index sets, and the delays of either mark may be signed.
-/

noncomputable section

open Finset Filter MeasureTheory
open scoped Topology

namespace Kpz.ThermalTransport.FiniteRow.Renewal

variable {I J : Type} {n : ℕ} {ρ σ : ℝ}

open Kpz.Setting

variable {p : I → ℂ} {l : I → ℤ} {A B C D k : ℝ}


structure Components (θ K C D a s u : ℝ) where
  Cell : Type
  Current : Type
  Spin : Type
  m : Cell → ℕ
  l : Current → ℤ
  r : Spin → ℤ
  w : Cell → ℝ
  V : Cell → ℝ
  q : Cell → ℂ
  p : Current → ℂ
  f : Spin → ℂ
  positive : ∀ j, 0 ≤ w j
  law : HasSum w 1
  variance : HasSum (fun j => w j * V j) (2*θ)
  second : HasSum (fun j => w j * (V j)^2) K
  transfer_sum : Summable (fun j => ‖q j - ((w j * (1-a^2/s^2*V j):ℝ):ℂ)‖)
  transfer : (∑' j, ‖q j - ((w j * (1-a^2/s^2*V j):ℝ):ℂ)‖) ≤ (C*a^3+D/s)/s^2
  lengths : Summable (fun j => ‖q j‖ * (m j:ℝ))
  moment : (∑' j, ‖q j‖ * (m j:ℝ)) ≤ D
  current : Delayed p l D D
  spin : Delayed f r (D*s^2) (D*s^2)
  mark : ‖(∑' i, p i) - ((2*(θ*a^2/s^2):ℝ):ℂ) * principal s a u‖ ≤ a*(C*a^3+D/s)/s

variable {K θ a s u : ℝ}

def smallRatio (θ K C D a s : ℝ) : Prop := K*a^4/(2*s^2) + (C*a^3 + D/s) ≤ θ*a^2

def markPrice (θ C D a u : ℝ) := D + markedCost a θ u (C*a^3+D)

namespace Components

variable (X : Components θ K C D a s u)

def pairing (k : ℝ) (N : ℕ) := stationary X.p X.l X.q X.m k N

def gram (k : ℝ) (N : ℕ) := stationary X.f X.r X.q X.m k N

theorem ordinary (hs : 1 ≤ s) (hsmall : smallRatio θ K C D a s) :
    Delayed X.q (fun j => (X.m j:ℤ)) (1-θ*a^2/s^2) D ∧
      ‖(1-∑' j, X.q j)-((2*(θ*a^2/s^2):ℝ):ℂ)‖ ≤ (C*a^3+D/s)/s^2 :=
  variance_gap hs X.positive X.law X.variance X.second X.transfer_sum X.transfer
    X.lengths X.moment hsmall

theorem gram_estimate (hs : 1 ≤ s) (ha : 0 < a) (hθ : 0 < θ)
    (hsmall : smallRatio θ K C D a s) (k : ℝ) (N : ℕ) :
    ‖X.gram k N‖ ≤ D/(θ*a^2)*s^4 :=
  gram_bound X.spin (X.ordinary hs hsmall).1 hs (by positivity) k N

theorem mark_estimate (hs : 1 ≤ s) (ha : 0 < a) (hθ : 0 < θ)
    (hD : 0 ≤ D) :
    ‖∑' i, X.p i‖ ≤ markPrice θ C D a u / s := by
  have hs₀ := zero_lt_one.trans_le hs
  refine (signed_amplitude hs ha hθ X.mark).trans ?_
  have hds := div_le_self hD hs
  unfold markPrice
  apply div_le_div_of_nonneg_right _ hs₀.le
  refine le_trans ?_ (le_add_of_nonneg_left hD)
  unfold markedCost
  gcongr

end Components

def fluctuation (θ C D a u : ℝ) :=
  coefficientCost (markPrice θ C D a u) (θ*a^2) + (1+3*|u|)*D/(θ*a)

theorem Components.pairing_estimate (X : Components θ K C D a s u)
    (hs : 1 ≤ s) (ha : 0 < a) (hθ : 0 < θ) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hsmall : smallRatio θ K C D a s) (k : ℝ) {N : ℕ} (hn : s^4 ≤ (N:ℝ)) :
    ‖X.pairing k N - principal s a u‖ ≤
      ((1+3*|u|)*C/θ)*s*a^2 + fluctuation θ C D a u * (1+|k| *s^3) := by
  obtain ⟨hq,hp⟩ := X.ordinary hs hsmall
  have hg := (norm_tsum_le_tsum_norm hq.abs).trans hq.mass
  have hd : D ≤ markPrice θ C D a u := by
    unfold markPrice markedCost
    exact le_add_of_nonneg_right (by positivity)
  have hm := estimate (X.current.mono hd hd) (hq.mono le_rfl hd)
    hs (by positivity) (X.mark_estimate hs ha hθ hD) k hn
  have he := scalar_error hs ha hθ hC hD hp X.mark hg
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add hm he).trans ?_)
  have hs₀ := zero_lt_one.trans_le hs
  have h : (1+3*|u|)*D/(θ*a) ≤ (1+3*|u|)*D/(θ*a) * (1+|k| *s^3) :=
    le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (by positivity))
  unfold fluctuation
  rw [add_mul]
  linarith only [h]

end Kpz.ThermalTransport.FiniteRow.Renewal
