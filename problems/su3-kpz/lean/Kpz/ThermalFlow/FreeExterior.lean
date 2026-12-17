import Kpz.ThermalTransport.OutsideLag

/-!
# Exterior scattering tested on a free Gibbs suffix

A mark placed before the current can leave the current entirely
inside the free suffix. A local test to the left of the mark then
requires only the free Gibbs expectation of the scattered current.
This version does not require an antiunitary symmetry of the bond.
-/

noncomputable section

open Matrix Kpz.Setting Kpz.Rows Kpz.Rows.Finite Kpz.Lax Kpz.CurrentBound Kpz.LaxFamily
open Kpz.ThermalState Kpz.ThermalState.Block Kpz.ThermalCurrent Kpz.Yangian
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace Kpz.ThermalTransport
open Auxiliary Renewal

variable {d n m s p i j l r k : ℕ} [NeZero d] {η : Bond d} {β C z δ : ℝ}
    {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] {R : Gate α d}
    {X : Obs d n} {u : Mark} {q : One d}

/-- The estimate only depends on how many sites precede the current.
The free interval may extend arbitrarily far on the other side. -/
def FreeOutside (η : Bond d) (β : ℝ) (q : One d) (R : Gate α d)
    (s : ℕ) (C : ℝ) (p : ℕ) : Prop :=
  ∀ m : ℕ, 1 ≤ m → ∀ k : ℕ, C * ((1+k+m:ℕ):ℝ)^p ≤ s →
    ∀ n x : ℕ, x+2 ≤ k → x+2 ≤ n →
      ‖contract (freeState η β n) (swept (R.pow m) (padL d 0 n x 2 (η.jcur2 q)))‖ ≤
        C * ((1+k+m:ℕ):ℝ)^p / (s:ℝ)^2

/-- Either the blocks at the current or the free suffix containing it
can be used for the exterior part of the window. -/
def Exterior (η : Bond d) (β : ℝ) (q : One d) (R : Gate α d)
    (s : ℕ) (C : ℝ) (p : ℕ) : Prop :=
  OutsideBound η β q R s C p ∨ FreeOutside η β q R s C p

namespace Renewal

theorem right_suffix {M : ℝ} (he : l+r+2 = n) (hm : u ∈ fitting l r)
    (hk : Mark.width u ≤ k) (hr : k ≤ r) (hx : Within X i j) (hj : j ≤ l)
    (Z : Obs d 2) (hb : ∀ b x : ℕ, x+2 ≤ k → x+2 ≤ b →
      ‖contract (freeState η β b) (swept R (padL d 0 b x 2 Z))‖ ≤ M) :
    ∃ W : Obs d n, freeNorm η β W ≤ M ∧
      ntr (density η β l r n u * (Xᴴ * R.TcU (padL d 0 n (l+k) 2 Z))) =
      ntr (density η β l r n u * (Xᴴ * W)) := by
  obtain ⟨hl,hr'⟩ := (fit_iff _ _ _).mp hm
  have hlen : ((l-Mark.left u)+Mark.width u)+(r-Mark.right u) = n := by
    unfold Mark.width; omega
  clear he
  subst n
  let a := (l-Mark.left u)+Mark.width u
  let b := r-Mark.right u
  let x := k-(Mark.right u+2)
  have ha : l ≤ a := by unfold a Mark.width; omega
  have he : a+x = l+k := by unfold a x; unfold Mark.width at *; omega
  have hk' : x+2 ≤ k := by unfold x; unfold Mark.width at hk; omega
  have hb' : x+2 ≤ b := by unfold x b; unfold Mark.width at hk; omega
  let Y := padL d 0 b x 2 Z
  let Q := contract (freeState η β b) (swept R Y)
  obtain ⟨X₀,hX₀⟩ := hx 0 a (by omega) (by omega) (by unfold a; omega)
  have hy : padL d 0 (a+b) (l+k) 2 Z = back a b Y := by
    rw [back,show Y = padL d 0 b x 2 Z from rfl,pad_nested le_rfl hb',he]
  refine ⟨front a b (ptrA (registerSweep R Q a)),?_,?_⟩
  · exact (freeNorm_op _ _ _).trans ((Experiment.norm_padL_le (by omega : 0+a ≤ a+b) _ _).trans
      ((norm_ptrA _).trans ((norm_spin R _ _).trans (hb b x hk' hb'))))
  rw [density_last,hX₀,hy]
  exact transmit_test R _ _ X₀ Y (freeState_normalized η β b)

end Renewal

namespace GibbsLimit
variable (g : GibbsLimit η β)

theorem exterior_pair (S : Scale (Z η β)) (hsym : CurrentSymmetry η q R)
    (h : Exterior η β q R s C p)
    (hC : 0 ≤ C) (hm : 1 ≤ m) (hs : C * ((1+k+m:ℕ):ℝ)^p ≤ s)
    (hn : l+r+2 = n) (hx : Within X i j) (hj : j ≤ n)
    (hd : j+k ≤ l ∨ l+k ≤ i) (hz : 1 < z) (hδ : 0 ≤ δ)
    (ht : ∀ l r, ∑ u ∈ fitting l r,
      chance (law η β S) l r u * z^Mark.width u ≤ z^k * δ^2) :
    ‖gibbs (η.HZ 0 n) β (Xᴴ * (R.pow m).TcU
      (padL d 0 n l 2 (g.testBond q)))‖ ≤
      freeNorm η β X * (2*((k:ℝ)+1)*g.exteriorCost q m k s C p +
        δ*‖g.testBond q‖) := by
  rcases h with h|h
  · exact g.exterior_lag S hsym h hC hm hs hn hx hj hd hz hδ (ht l r)
  have hM := g.exteriorCost_nonneg q m k s hC p
  rcases hd with ha|ha
  · have he : l-k+(r+k)+2 = n := by omega
    refine (mark_bound S he X _ hM hz hδ (ht _ _) ?_).trans
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl
        (mul_le_mul_of_nonneg_left ((sweep_op _ _).trans (Experiment.norm_padL_le (by omega) _ _)) hδ))
          (freeNorm_nonneg _ _ _))
    intro u hu hk
    have he' : l-k+k=l := by omega
    have hw := right_suffix (R:=R.pow m) (β:=β) (η:=η) (M:=g.exteriorCost q m k s C p)
      he hu hk (by omega) hx (by omega) (g.testBond q) (fun b x hx' hb => by
        change ‖contract _ (swept _ (padL _ _ _ _ _ ((g.scaleCurrent q:ℂ) • η.jcur2 q)))‖ ≤ _
        rw [swept,map_smul,map_smul,Matrix.mul_smul,Matrix.smul_mul,map_smul,norm_smul,
          Complex.norm_of_nonneg (g.scaleCurrent_nonneg _)]
        exact mul_le_mul_of_nonneg_left (h m hm k hs b x hx' hb) (g.scaleCurrent_nonneg _))
    rwa [he'] at hw
  refine (mark_bound S hn X _ hM hz hδ (ht _ _) ?_).trans
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left ((sweep_op _ _).trans (Experiment.norm_padL_le (by omega) _ _)) hδ))
        (freeNorm_nonneg _ _ _))
  intro u hu hk
  refine ⟨0,(freeNorm_op _ _ _).trans (norm_zero.trans_le hM),?_⟩
  rw [left_mark g hsym m hn hu hk hx ha hj,Matrix.mul_zero,Matrix.mul_zero,ntr_zero]

end GibbsLimit
end Kpz.ThermalTransport
