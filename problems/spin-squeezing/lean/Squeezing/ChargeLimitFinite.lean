module

public import Squeezing.ChargeLimitAxis
public import Squeezing.ChargeLimitReadout
public import Squeezing.ChargeLimitMass

@[expose] public section

/-!
# A universal finite-sample lower bound on spin cost
-/

noncomputable section
namespace Squeezing.ChargeLimit
open ChainOperators Conjecture GuardHilbert HybridGibbs Mixed MixedNoise
open GraphEnergy GraphEnergy.Thermal GraphEnergy.MeanField ProductEnergy
open Velocity hiding prepared
open Velocity.Pointer TowerIdentity
open Ward hiding ad
open scoped InnerProductSpace
open GibbsSymmetry Exchange FieldRotation HybridProduct SignedReadout ThermalTail SpinBath OAT
open Filter
open scoped Topology
variable {N : ℕ} {σ L R A B G T U F H : Op N} {p x h s t b z C u v q : ℝ}

open DiffuseSpin (product_density detector detector_sq detector_pos detector_plane)
variable {a c y r w : ℝ}

def capacity (N : ℕ) (p : ℝ) := Real.sqrt N*p

def loss (l : ℝ) := 1+3/Real.sqrt l+1/l

theorem capacity_sq (N : ℕ) (p : ℝ) : capacity N p ^2 = N*p^2 := by
  rw [capacity,mul_pow,Real.sq_sqrt (by positivity)]

theorem finite_number (hn : 0 < (N:ℝ)) (hp : 0 < p) (ht : 0 < t) (hu : 0 ≤ u)
    (he : a^2+b^2=1) (hq : 0 ≤ q) (ha : |a| ≤ p*Real.sqrt q)
    (hr : r ≤ p * Real.sqrt q * Real.sqrt N/2)
    (hy : |b| * (u*Real.sqrt N/2*t) ≤ |a| * (N*p/2*t+1/(2*p)) +
      Real.sqrt t * (r+|a| *Real.sqrt N)) :
    u^2 ≤ q * (N*p^4) * ((u/capacity N p)^2 + loss (N*p^2*t)^2) := by
  have hc : 0 < capacity N p := mul_pos (Real.sqrt_pos.mpr hn) hp
  have hv : |b| * u ≤ p * Real.sqrt q * (capacity N p * loss (N*p^2*t)) := by
    apply le_of_mul_le_mul_right _ (show 0 < Real.sqrt N/2*t by positivity)
    rw [mul_assoc (|b|),←mul_assoc u,←mul_div_assoc u]
    refine hy.trans ?_
    calc
      _ ≤ p * Real.sqrt q * (N*p/2*t+1/(2*p)) + Real.sqrt t *
          (p * Real.sqrt q * Real.sqrt N/2 + p * Real.sqrt q * Real.sqrt N) :=
        add_le_add (mul_le_mul_of_nonneg_right ha (by positivity))
          (mul_le_mul_of_nonneg_left (add_le_add hr (mul_le_mul_of_nonneg_right ha
            (by positivity))) (by positivity))
      _ = _ := by
        rw [loss,Real.sqrt_mul (by positivity : 0 ≤ (N:ℝ)*p^2),Real.sqrt_mul hn.le,
          Real.sqrt_sq hp.le,capacity]
        field_simp
        ring_nf
        rw [Real.sq_sqrt hn.le,Real.sq_sqrt ht.le]
        ring
  have h₁ := pow_le_pow_left₀ (abs_nonneg _) ha 2
  have h₂ := sq_le_sq.mpr (show |b*u| ≤ |p * Real.sqrt q * (capacity N p * loss (N*p^2*t))| by
    rw [abs_mul,abs_of_nonneg (show 0 ≤ u from hu)]
    exact hv.trans (le_abs_self _))
  rw [sq_abs,mul_pow,Real.sq_sqrt hq] at h₁
  rw [mul_pow,mul_pow,mul_pow,mul_pow,Real.sq_sqrt hq,capacity_sq] at h₂
  rw [div_pow,capacity_sq]
  have hx : N*p^4 * (u^2/(N*p^2)) = p^2*u^2 := by field_simp
  rw [mul_assoc q,mul_add,hx]
  linear_combination u^2 * h₁ + h₂ - u^2 * he

theorem finite (hu : U ∈ unitary (Op N)) (hz : Commute U (jz N))
    (hp : 0 < p) (hb : p ≤ 1) (hn : 2 ≤ N)
    (d : Centered (evolve U (state N p 0))) (hw : Witness (evolve U (state N p 0)) q)
    (hc : 0 ≤ u) (hs : (u+6)^4 ≤ N) :
    u^2 ≤ q * (N*p^4) * ((u/capacity N p)^2 + loss (N*p^2*mass N u)^2) := by
  have hN : 0 < (N:ℝ) := Nat.cast_pos.mpr d.size
  obtain ⟨a,b,he,ha,hr⟩ := axis hu hz hp hb hn d hw
  exact finite_number hN hp ((by positivity : 0 < Real.exp (-price u)/2).trans_le
    (lower hN hc hs)) hc he (d.witness_nonnegative hw) ha hr (screen_bound hu hz hp hb d u a b)

end Squeezing.ChargeLimit
