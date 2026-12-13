module

public import Squeezing.SharpPressureCoin

@[expose] public section

/-!
# Conditioning on one side of a random cut

We keep the zero coordinates after conditioning. Since the next
estimate is uniform over all centered bounded coordinate laws, no
comparison of the masked and unmasked random vectors is needed.
-/

noncomputable section
namespace Squeezing.SharpPressure

open GraphEnergy GraphEnergy.MeanField Exchange Finset ProductEnergy
open ProductEnergy.TwoPoint (mix shuffle cut off fair fair_total fair_nonneg cut_entry)

variable {N : ℕ} {p : Fin N → ℝ} {x : Fin N → Bool → ℝ} {T : Mat N}

def mask (x : Fin N → Bool → ℝ) (b : Config N) (i : Fin N) (s : Bool) :=
  if b i then 0 else x i s

def gain (T : Mat N) (b : Config N) (v : Fin N → ℝ) (i : Fin N) :=
  if b i then 4*T.mulVec v i else 0

def across (T : Mat N) (b : Config N) (v w : Fin N → ℝ) :=
  ∑ i, ∑ j, 4*cut T b i j*(v i*w j)

theorem Coin.masked (h : Coin p x) (b : Config N) : Coin p (mask x b) := by
  refine ⟨h.bias,fun i s => ?_,fun i => ?_⟩
  · unfold mask
    split
    · simp
    exact h.bound _ _
  cases he : b i
  · simpa [mask,he] using h.centered i
  simp [mask,he]

theorem mix_mass (p : Fin N → ℝ) (b z y : Config N) :
    massCoin p (mix b z y)*massCoin p (mix b y z) = massCoin p z*massCoin p y := by
  unfold massCoin
  rw [←prod_mul_distrib,←prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  cases h : b i <;> simp [mix,h,mul_comm]

theorem mix_across (T : Mat N) (x : Fin N → Bool → ℝ) (b z y : Config N) :
    across T b (value x (mix b z y)) (value x (mix b y z)) =
      across T b (value x z) (value x z) := by
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  cases h : b i <;> cases g : b j <;> simp [cut,h,g,value,mix]

theorem decouple (T : Mat N) (p : Fin N → ℝ) (x : Fin N → Bool → ℝ) (b : Config N) :
    ∑ z, massCoin p z * Real.exp (across T b (value x z) (value x z)) =
      ∑ y, massCoin p y * ∑ z, massCoin p z *
        Real.exp (across T b (value x z) (value x y)) := by
  let F := fun zy : Config N × Config N =>
    massCoin p zy.2 * massCoin p zy.1 * Real.exp (across T b (value x zy.1) (value x zy.2))
  have he (z y : Config N) : F (shuffle b (z,y)) =
      massCoin p y * (massCoin p z * Real.exp (across T b (value x z) (value x z))) := by
    change massCoin p (mix b y z) * massCoin p (mix b z y) *
      Real.exp (across T b (value x (mix b z y)) (value x (mix b y z))) = _
    rw [mix_mass,mix_across,mul_assoc]
  have ht : ∑ z, massCoin p z = 1 := coin_total p
  conv_rhs =>
    simp only [Finset.mul_sum,
      ←mul_assoc (massCoin p _) (massCoin p _)]
  rw [sum_comm (f:=fun y z => massCoin p y*massCoin p z*
    Real.exp (across T b (value x z) (value x y)))]
  change _ = ∑ z, ∑ y, F (z,y)
  rw [←Fintype.sum_prod_type F,←(shuffle b).sum_comp F,Fintype.sum_prod_type]
  simp_rw [he,←sum_mul,ht,one_mul]

theorem linearize (T : Mat N) (x : Fin N → Bool → ℝ) (b z y : Config N) :
    across T b (value x z) (value x y) =
      ∑ i, gain T b (value (mask x b) y) i * value x z i := by
  refine sum_congr rfl fun i _ => ?_
  cases h : b i
  · simp [gain,cut,h]
  simp only [gain,h,↓reduceIte,Matrix.mulVec,dotProduct,Finset.mul_sum,Finset.sum_mul]
  refine sum_congr rfl fun j _ => ?_
  cases g : b j <;> simp [cut,value,mask,h,g]
  ring

theorem gain_square (hs : T.IsSymm) (b : Config N) (v : Fin N → ℝ) :
    (∑ i, (gain T b v i)^2/2) ≤ quad ((8:ℝ) • T^2) v := by
  rw [quad_scale,quad_square hs,Finset.mul_sum]
  refine sum_le_sum fun i _ => ?_
  unfold gain
  split
  · exact le_of_eq (by ring)
  simpa using mul_nonneg (show (0:ℝ) ≤ 8 by norm_num) (sq_nonneg (T.mulVec v i))

theorem Coin.cut (h : Coin p x) (hs : T.IsSymm) (b : Config N) :
    ∑ z, massCoin p z * Real.exp (across T b (value x z) (value x z)) ≤
      mgf p (mask x b) ((8:ℝ) • T^2) := by
  rw [decouple]
  refine sum_le_sum fun y _ => mul_le_mul_of_nonneg_left ?_ (h.mass _)
  simp_rw [linearize]
  exact (h.linear _).trans (Real.exp_le_exp.mpr (gain_square hs _ _))

end Squeezing.SharpPressure
