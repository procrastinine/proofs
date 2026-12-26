import Kpz.ThermalCells.RingError

/-!
# The zero-momentum limit on periodic chains

The two local observables may differ. The estimate is uniform on
an interval of times proportional to the size of the ring, and
its error remains negligible after multiplication by the size.
-/

noncomputable section

open Matrix Finset Filter Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Setting Kpz.Singlet
open Kpz.Rows Kpz.ThermalState Kpz.ThermalTransport
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator

namespace Kpz.Yangian.Periodic

variable {d n m o r : ℕ} [NeZero d] {h : Two d} {hh : hᴴ = h} {β t : ℝ}

namespace Comparison

variable (D : Comparison hh β) {f : One d} (G : GibbsLimit (openBond hh) β f)

def factor (X W : Two d) :=
  (D.insideCost X W + D.outsideCost X W * geomMass D.rate)*D.ρ⁻¹

def costAt (X W : Two d) (n : ℕ) := D.factor X W * n * D.rate^n

lemma factor_nonneg (X W : Two d) : 0 ≤ D.factor X W :=
  mul_nonneg (add_nonneg (D.inside_nonneg X W)
    (mul_nonneg (D.outside_nonneg X W) (geomMass_nonneg D.rate_positive.le)))
    (inv_nonneg.mpr D.rate_pos.le)

lemma cost_nonneg (X W : Two d) (n : ℕ) : 0 ≤ D.costAt X W n :=
  mul_nonneg (mul_nonneg (D.factor_nonneg X W) (Nat.cast_nonneg _))
    (pow_nonneg D.rate_positive.le _)

theorem weighted_cost (X W : Two d) :
    Tendsto (fun n : ℕ => (n:ℝ)*D.costAt X W n) atTop (𝓝 0) := by
  have hv := (tendsto_pow_const_mul_const_pow_of_lt_one 2
    D.rate_positive.le D.rate_lt).const_mul (D.factor X W)
  rw [mul_zero] at hv
  refine hv.congr (fun n => ?_)
  unfold costAt
  ring

lemma length (hn : 64 ≤ n) (hv : 128*speedFor D.K*t ≤ (n:ℝ)) :
    speedFor D.K*t ≤ (n/64:ℕ) := by
  have hb : (n:ℝ) ≤ 128*((n/64:ℕ):ℝ) := by
    exact_mod_cast (show n ≤ 128*(n/64) by omega)
  linarith

lemma accumulate (X W : Two d) (hn : 64 ≤ n) :
    n * (D.insideCost X W * D.ρ^(n/64)) +
      D.outsideCost X W * D.ρ^(n/64) * geomMass D.rate ≤ D.costAt X W n := by
  have hb : 0 ≤ D.outsideCost X W * D.ρ^(n/64) * geomMass D.rate :=
    mul_nonneg (mul_nonneg (D.outside_nonneg X W) (pow_nonneg D.rate_pos.le _))
      (geomMass_nonneg D.rate_positive.le)
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  refine (add_le_add le_rfl (le_mul_of_one_le_left hb hn')).trans ?_
  rw [← mul_add,show D.insideCost X W * D.ρ^(n/64) +
      D.outsideCost X W * D.ρ^(n/64) * geomMass D.rate =
      (D.insideCost X W + D.outsideCost X W * geomMass D.rate) * D.ρ^(n/64) by ring]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (D.floor_rate n)
    (add_nonneg (D.inside_nonneg X W) (mul_nonneg (D.outside_nonneg X W)
      (geomMass_nonneg D.rate_positive.le)))) (Nat.cast_nonneg _)).trans_eq ?_
  unfold costAt factor
  ring

theorem finite_error (X W : Two d) (hx : Xᴴ = X) (hn : 64 ≤ n+1)
    (ht : 0 ≤ t) (hv : speedFor D.K*t ≤ ((n+1)/64:ℕ)) :
    ‖fieldExtensive (by omega : 4 ≤ n+1) h X W β t f -
      ∑ x ∈ univ.map (separation (n+1)), G.bondPair X W t x‖ ≤
      ((n+1:ℕ):ℝ)*(D.insideCost X W * D.ρ^((n+1)/64)) := by
  rw [fieldExtensive_eq,Finset.sum_map,← Finset.sum_sub_distrib]
  refine (norm_sum_le_of_le univ (n:=fun _ => D.insideCost X W * D.ρ^((n+1)/64))
    (fun k _ => D.field_centered_error G X W hx hn k ht hv)).trans_eq ?_
  rw [Finset.sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]

theorem field_zero_wave [NeZero n] (hL : 4 ≤ n) (X W : Two d) (hx : Xᴴ = X) (hn : 64 ≤ n)
    (ht : 0 ≤ t) (hv : 128*speedFor D.K*t ≤ (n:ℝ)) :
    ‖fieldExtensive hL h X W β t f -
      G.equilibrium.phi (G.form.embed (bondDensity X)) (G.form.embed (bondDensity W)) 0 t‖ ≤
      D.costAt X W n := by
  cases n with
  | zero => omega
  | succ n =>
    have hl := D.length hn hv
    have he : G.equilibrium.phi (G.form.embed (bondDensity X))
        (G.form.embed (bondDensity W)) 0 t = ∑' x, G.bondPair X W t x := by
      simp only [Equilibrium.phi,Kpz.Setting.ph,Complex.ofReal_zero,mul_zero,zero_mul,neg_zero,
        Complex.exp_zero,one_mul]
      rfl
    rw [he]
    refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
      ((add_le_add (D.finite_error G X W hx hn ht hl) ?_).trans (D.accumulate X W hn))
    rw [norm_sub_rev]
    exact D.remainder G X W hx hn ht hl

theorem zero_wave (G : GibbsLimit (openBond hh) β) [NeZero n] (hL : 4 ≤ n) (X W : Two d) (hx : Xᴴ = X) (hn : 64 ≤ n)
    (ht : 0 ≤ t) (hv : 128*speedFor D.K*t ≤ (n:ℝ)) :
    ‖extensive hL h X W β t -
      G.equilibrium.phi (G.form.embed (bondDensity X)) (G.form.embed (bondDensity W)) 0 t‖ ≤
      D.costAt X W n := by
  simpa only [fieldExtensive_zero] using D.field_zero_wave G hL X W hx hn ht hv

end Comparison
end Kpz.Yangian.Periodic
