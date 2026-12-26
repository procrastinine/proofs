import Kpz.ThermalCorrected.RightField

/-!
# Measuring a current in the product state

The current on bond i is a commutator with the spin on site i+1.
Every correction disjoint from that site therefore contributes zero.
Among the pair terms that reach the first site, a spin rotation at
that site gives a second exact cancellation.
-/

noncomputable section
open Matrix Finset Filter Topology
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
open Kpz.Lax Kpz.LaxFamily Kpz.Setting Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Experiment
open Kpz.Yangian.Periodic Kpz.Yangian.Thermodynamic

namespace Kpz.ThermalState

open Kpz.Yangian.Corrected Kpz.ThermalTransport.FiniteRow
attribute [local instance 100] LieRing.ofAssociativeRing

variable {d n i : ℕ} [NeZero d] {η : Bond d} {S : Cartesian (One d)}
  {p q : One d} {H X : Obs d n} {γ : Type} [Fintype γ] [DecidableEq γ]

omit [NeZero d] in
lemma spin_insertion {j : Fin n} {a b c : One d}
    (hab : adM a b = Complex.I • c) (hc : Commute H (loc j a))
    (hx : Commute (loc j a) X) :
    gibbs H 1 (loc j c * X) = 0 := by
  have he : loc j a * (loc j b * X) - (loc j b * X) * loc j a =
      Complex.I • (loc j c * X) := by
    rw [Matrix.mul_assoc _ X,← hx.eq,← Matrix.mul_assoc,← Matrix.mul_assoc,← Matrix.sub_mul,
      ← ad_apply,ad_loc,hab,loc_smul,Matrix.smul_mul]
  have hg := congrArg (gibbs H 1) he
  rw [gibbs_sub,gibbs_cycle _ _ _ _ hc,sub_self,gibbs_smul] at hg
  exact (mul_eq_zero.mp hg.symm).resolve_left Complex.I_ne_zero

omit [NeZero d] in
lemma spin_insert_all {j : Fin n} (v : Cartesian.Vector S S)
    (hc : ∀ a, Commute H (loc j (S a))) (hx : ∀ a, Commute (loc j (S a)) X) (a : Fin 3) :
    gibbs H 1 (loc j (S a) * X) = 0 := by
  fin_cases a
  · exact spin_insertion (b:=S 2) v.yz (hc 1) (hx 1)
  · exact spin_insertion (b:=S 0) v.zx (hc 2) (hx 2)
  · exact spin_insertion (b:=S 1) v.xy (hc 0) (hx 0)

lemma pad_disjoint_site {m : ℕ} (hi : i+m ≤ n) (Z : Obs d m) (j : Fin n)
    (hj : j.val < i ∨ i+m ≤ j.val) (Y : One d) :
    Commute (loc j Y) (padL d 0 n i m Z) := by
  have h := pad_avoid hi Z j.val hj Y
  rw [dite_eq_left j.isLt] at h
  exact h.symm

omit [NeZero d] in
lemma product_pair_zero {H M : Obs d (n+1)} (v : Cartesian.Vector S S)
    (hc : ∀ a, Commute H (loc 0 (S a))) (hm : ∀ Y : One d, Commute (loc 0 Y) M)
    {j : Fin (n+1)} (hj : 0 ≠ j) (a b : Fin 3) :
    gibbs H 1 (M * (loc 0 (S a) * loc j (S b))) = 0 := by
  rw [← mul_assoc,← (hm _).eq,mul_assoc]
  exact spin_insert_all v hc (fun c => (hm _).mul_right (loc_comm hj _ _)) a

theorem remove_first (P : Pattern S γ) {r : ℕ} (hw : ∀ c, P.width c ≤ r)
    (hp : pᴴ = p) (hs : ∀ a, Commute p (S a)) (η : Bond d) (hi : 1 ≤ i)
    (hr : r ≤ i+1) (hn : i+2 ≤ n+1) :
    gibbs (loc (0 : Fin (n+1)) p + (rightField hp).HZ 0 (n+1)) 1
      (padL d 0 (n+1) i 2 (η.jcur2 (S 2)) * P.charge (n+1)) =
    gibbs ((rightField hp).HZ 0 (n+1)) 1
      (padL d 0 (n+1) i 2 (η.jcur2 (S 2)) * P.charge (n+1)) := by
  let K := (rightField hp).HZ 0 (n+1)
  let M := padL d 0 (n+1) i 2 (η.jcur2 (S 2))
  have hm : ∀ Y : One d, Commute (loc 0 Y) M := pad_disjoint_site hn _ 0 (by simp; omega)
  have hK (Y : One d) : Commute (loc 0 Y) K := by
    rw [show K = _ from rightField_HZ hp n]
    exact Commute.sum_right _ _ _ fun j _ => loc_comm (Ne.symm (Fin.succ_ne_zero j)) _ _
  have hL (a) (j : Fin (n+1)) : Commute (loc 0 p+K) (loc j (S a)) := by
    refine Commute.add_left ?_ (rightField_site hp (hs a) _)
    by_cases h : 0 = j
    · rw [h,commute_iff_eq,loc_mul_loc,loc_mul_loc,(hs a).eq]
    exact loc_comm h _ _
  have hrest (Z : Obs d (n+1)) (hZ : ∀ Y : One d, Commute (loc 0 Y) Z) :
      gibbs (loc 0 p+K) 1 (M*Z) = gibbs K 1 (M*Z) :=
    detached_rest 0 hp ((rightField hp).HZ_conjTranspose _ _) hK
      (fun Y => (hm Y).mul_right (hZ Y)) 1
  have hpair (x y : Fin (n+1)) (hxy : x < y) (a b : Fin 3) :
      gibbs (loc 0 p+K) 1 (M * (loc x (S a)*loc y (S b))) =
      gibbs K 1 (M * (loc x (S a)*loc y (S b))) := by
    have hy : 0 ≠ y := ne_of_lt (lt_of_le_of_lt (Fin.zero_le _) hxy)
    by_cases hx : 0 = x
    · subst x
      rw [product_pair_zero P.spin (fun c => hL c 0) hm hy,
        product_pair_zero P.spin (fun c => rightField_site hp (hs c) 0) hm hy]
    exact hrest _ fun Y => Commute.mul_right (loc_comm hx Y _) (loc_comm hy Y _)
  simp only [Pattern.charge,Cartesian.Family.corrected,Cartesian.Family.Z,one_smul,
    Pi.add_apply,Cartesian.pairs,Finset.sum_apply,Matrix.mul_add,Matrix.mul_sum,gibbs_add,gibbs_sum]
  refine congrArg₂ (· + ·) (sum_congr rfl fun y hy => sum_congr rfl fun x hx => ?_)
    (sum_congr rfl fun z hz => ?_)
  · have hy' := (mem_Ico.mp hy).2
    have hx' := (mem_Ico.mp hx).2
    let j : Fin (n+1) := ⟨x,by omega⟩
    let k : Fin (n+1) := ⟨y,hy'⟩
    change gibbs (loc 0 p+K) 1 (M * (Pattern.spinAt S (n+1) x 0 * Pattern.spinAt S (n+1) y 1 -
        Pattern.spinAt S (n+1) x 1 * Pattern.spinAt S (n+1) y 0)) =
      gibbs K 1 (M * (Pattern.spinAt S (n+1) x 0 * Pattern.spinAt S (n+1) y 1 -
        Pattern.spinAt S (n+1) x 1 * Pattern.spinAt S (n+1) y 0))
    simp only [Pattern.spinAt,dite_eq_left hy',dite_eq_left (show x < n+1 by omega),
      Matrix.mul_sub,gibbs_sub]
    exact congrArg₂ (· - ·) (hpair j k hx' 0 1) (hpair j k hx' 1 0)
  · have hz' : z.2 + P.width z.1 ≤ n+1 := (mem_filter.mp hz).2.2
    change gibbs (loc 0 p+K) 1 (M * P.place (n+1) z 2) = gibbs K 1 (M * P.place (n+1) z 2)
    rw [P.place_fits z hz']
    by_cases h : 0 < z.2
    · exact hrest _ (pad_disjoint_site hz' _ 0 (.inl h))
    have hs' := hw z.1
    let j : Fin (n+1) := ⟨i+1,by omega⟩
    have hx := pad_disjoint_site hz' (P.term z.1 2) j (.inr (by simp [j]; omega)) (S 2)
    exact (local_current_zero η hn (hL 2 j) hx 1).trans
      (local_current_zero η hn (rightField_site hp (hs 2) j) hx 1).symm

end Kpz.ThermalState
