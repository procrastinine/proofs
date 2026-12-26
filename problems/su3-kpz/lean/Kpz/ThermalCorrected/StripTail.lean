import Kpz.ThermalCorrected.StripRight

/-!
# Bounds on the expansion to the right

A configuration that reaches the measured operator has a total length of
at least the distance to it. The exponential moment of the length bounds
its probability. The small factor at the last edge compensates the norm of
the register spin.
-/

noncomputable section

open Finset

namespace Kpz.ThermalTransport.FiniteRow.Renewal.Cluster.Rates

open Kpz.ThermalState.Block

variable {L : Law} {m N : ℕ} (R : Rates L m)

/-- Exponentially tilted mass of all strings of connected cells. -/
def stringMass := ∑' t : List (Cell m),
  weight (Cell.prob L) t * R.q^t.length * Real.exp (R.c*Cell.total t)

lemma string_term (t : List (Cell m)) :
    0 ≤ weight (Cell.prob L) t * R.q^t.length * Real.exp (R.c*Cell.total t) :=
  mul_nonneg (mul_nonneg (weight_nonneg (fun i => (Cell.positive L i).le) t)
    (pow_nonneg R.pos.le _)) (Real.exp_pos _).le

lemma stringMass_nonneg : 0 ≤ R.stringMass := tsum_nonneg R.string_term

lemma string_sum (s : Finset (List (Cell m))) :
    ∑ t ∈ s, weight (Cell.prob L) t * R.q^t.length * Real.exp (R.c*Cell.total t) ≤
      R.stringMass := R.list_moment.sum_le_tsum s fun t _ => R.string_term t

/-- A bound that decays in the remaining distance decays in the whole
distance after summing over the strings in between. -/
theorem decay_sum {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {f : List (Cell m) → E} {A x : ℝ} (hA : 0 ≤ A) (hx : 0 ≤ x) (hq : x ≤ R.q)
    (h : ∀ t ∈ Cell.strings m N,
      ‖f t‖ ≤ A * x^t.length * Real.exp (-(R.c*((N-Cell.total t : ℕ):ℝ)))) :
    ‖∑ t ∈ Cell.strings m N, weight (Cell.prob L) t • f t‖ ≤
      A * R.stringMass * Real.exp (-(R.c*N)) := by
  have hs := mul_le_mul_of_nonneg_left (R.string_sum (Cell.strings m N))
    (mul_nonneg hA (Real.exp_pos (-(R.c*N))).le)
  refine (norm_sum_le _ _).trans (le_trans ?_ (hs.trans_eq (by ring)))
  rw [Finset.mul_sum]
  refine sum_le_sum fun t ht => ?_
  have hw : 0 ≤ weight (Cell.prob L) t := weight_nonneg (fun i => (Cell.positive L i).le) t
  have hn := Cell.mem_strings.mp ht
  have he : Real.exp (-(R.c*((N-Cell.total t : ℕ):ℝ))) =
      Real.exp (-(R.c*N)) * Real.exp (R.c*Cell.total t) := by
    rw [← Real.exp_add]
    congr 1
    rw [Nat.cast_sub hn]
    ring
  rw [norm_smul,Real.norm_of_nonneg hw]
  calc
    _ ≤ weight (Cell.prob L) t * (A * R.q^t.length *
        (Real.exp (-(R.c*N)) * Real.exp (R.c*Cell.total t))) := by
      refine mul_le_mul_of_nonneg_left ((h t ht).trans ?_) hw
      rw [he]
      gcongr
    _ = _ := by ring

end Kpz.ThermalTransport.FiniteRow.Renewal.Cluster.Rates

namespace Kpz.ThermalTransport.FiniteRow.SpinMoment

open Kpz.Yangian Kpz.Yangian.Corrected Kpz.Yangian.Corrected.Symmetric
open Kpz.Lax Kpz.LaxFamily Kpz.ThermalCurrent Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Cartesian Rotation
open Kpz.Yangian.Corrected.Window Kpz.Yangian.Corrected.CellWord
open Matrix hiding row
open scoped Kronecker Matrix.Norms.L2Operator
open Kpz.ThermalState.Block Renewal
attribute [local instance 100] LieRing.ofAssociativeRing

variable {d n a b j k l e s m z : ℕ} [NeZero d] {ε : ℝ} {S : Cartesian (One d)}
  {W : Steps (Joint (SymIdx 2 s) d n)} {F : Cartesian (Joint (SymIdx 2 s) d n)}
  {η : Bond d} {β : ℝ} {Θ : Scale (Z η β)}

namespace Strip
variable (H : Strip W S e ε)
include H

theorem open_right (R : Cluster.Rates (law η β Θ) m) (hε : 0 ≤ ε) (hq : 2*ε ≤ R.q)
    (hm : e ≤ m+1) (hz : e ≤ z) (hzj : z+e ≤ j) (hj : j ≤ n) {P : Obs d n} {w v : ℝ}
    {Λ : AddMonoid.End (Joint (SymIdx 2 s) d n)}
    (hP : Weighted 0 z w P) (hv : 0 ≤ v) (hΛ : ∀ Z, ‖Λ Z‖ ≤ v*‖Z‖) :
    ‖openRight Θ W j e m F P Λ z‖ ≤
      w*v*(2*ε*‖F 2‖)*R.excess*R.stringMass*Real.exp (-(R.c*(j-e-z:ℕ))) := by
  have hE := R.excess_nonneg
  have hw := hP.nonneg_mass
  refine R.decay_sum (x:=2*ε) (by positivity) (by positivity) hq fun t ht => ?_
  have hn := Cell.mem_strings.mp ht
  have hz' : z+Cell.total t ≤ n := by omega
  obtain ⟨u,hu,hB⟩ := beyond_weighted (n:=n) (a:=z+Cell.total t) (k:=n-(z+Cell.total t))
    (e:=j-e-(z+Cell.total t)) η β Θ R (by omega) (by omega)
  rw [show z+Cell.total t+(n-(z+Cell.total t)) = n by omega] at hB
  have hb := ((hP.mul (string_weighted (η:=η) (β:=β) hz') (Nat.zero_le _) (by omega)).mul hB
    (Nat.zero_le _) hz').joint
    (Λ (linked (rotate _) (cells W e z (t.map Cell.size))
        ((turn (edge W e (z+Cell.total t)) - 1) (seen W j F (z+Cell.total t) 2))))
  have hw' : ∀ i ∈ t.map Cell.size, e ≤ i := by
    intro i hi
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hi
    exact hm.trans (Cell.lower x)
  have h₁ := H.edge_norm (k:=z+Cell.total t) (by omega) (by omega) (seen W j F (z+Cell.total t) 2)
  rw [seen_norm] at h₁
  have h₂ := H.linked_norm hε hz hw' (show z+(t.map Cell.size).sum ≤ n from hz')
    ((turn (edge W e (z+Cell.total t)) - 1) (seen W j F (z+Cell.total t) 2))
  rw [List.length_map] at h₂
  have hu₀ := hB.nonneg_mass
  rw [show j-e-z-Cell.total t = j-e-(z+Cell.total t) by omega]
  refine hb.trans ?_
  rw [mul_one]
  calc
    _ ≤ w*(R.excess*Real.exp (-(R.c*(j-e-(z+Cell.total t):ℕ)))) *
        (v*((2*ε)^t.length*(2*ε*‖F 2‖))) := by
      refine mul_le_mul (mul_le_mul_of_nonneg_left hu hw) ((hΛ _).trans
        (mul_le_mul_of_nonneg_left (h₂.trans (mul_le_mul_of_nonneg_left h₁ (by positivity))) hv))
        (norm_nonneg _) (by positivity)
    _ = _ := by ring

end Strip

end Kpz.ThermalTransport.FiniteRow.SpinMoment
