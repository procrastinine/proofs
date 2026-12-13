module

public import Quench.FK.Magnetization
public import Quench.FK.Order

/-!
# Three and four spins on any finite random-cluster graph

A centred spin contributes nothing if its cluster occurs just once. When
four identical marks have unit second moment, two distinct pairs of clusters
contribute one and a single cluster contributes the fourth moment. This
gives a lower bound for a connected four-point function even on graphs
with repeated vertices or wired boundary.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.FK

open Potts
variable {V C E : Type*} [Fintype V] [DecidableEq V] [Fintype C] [Nonempty C]
variable {r : Setoid V} {x y z w : V} {f g h : C → ℝ}

omit [Nonempty C] in
theorem colour_congr {F G : (V → C) → ℝ}
    (he : ∀ c : V → C, r ≤ Setoid.ker c → F c = G c) :
    colourMean r F = colourMean r G := by
  unfold colourMean colourSum
  congr 1
  refine sum_congr rfl fun c _ => ?_
  split
  · exact he _ ‹_›
  · rfl

theorem colour_three (r : Setoid V) (x y z : V)
    (hf : ∑ c, f c = 0) (hg : ∑ c, g c = 0) (hh : ∑ c, h c = 0) :
    colourMean r (fun c => f (c x) * g (c y) * h (c z)) =
      ((∑ c, f c * g c * h c) / q C) * (linked r (x,y) * linked r (x,z)) := by
  by_cases hy : r x y
  · rw [colour_congr (G := fun c => h (c z) * (f (c x) * g (c x)))
      (by intro c hc; rw [Setoid.ker_def.mp (hc hy), mul_comm])]
    rw [colour_pair _ _ _ h (fun c => f c * g c) hh]
    simp [linked,hy,show r z x ↔ r x z from ⟨r.symm',r.symm'⟩,mul_comm]
  by_cases hz : r x z
  · rw [colour_congr (G := fun c => g (c y) * (f (c x) * h (c x)))
      (by intro c hc; rw [Setoid.ker_def.mp (hc hz)]; ring)]
    rw [colour_pair _ _ _ g (fun c => f c * h c) hg]
    simp [linked,hy,mt r.symm' hy]
  have hi := isolated_colour r ![x,y,z] ![f,g,h] 0 hf
    (by intro i; fin_cases i <;> simp [mt r.symm' hy,mt r.symm' hz])
  simpa [Fin.prod_univ_succ,mul_assoc,linked,hy] using hi

omit [Nonempty C] in
private theorem four_isolated (hf : ∑ c, f c = 0)
    (hy : ¬r x y) (hz : ¬r x z) (hw : ¬r x w) :
    colourMean r (fun c => f (c x) * f (c y) * f (c z) * f (c w)) = 0 := by
  have hi := isolated_colour r ![x,y,z,w] (fun _ => f) 0 hf
    (by intro i; fin_cases i <;> simp [mt r.symm' hy,mt r.symm' hz,mt r.symm' hw])
  simpa [Fin.prod_univ_succ,mul_assoc] using hi

private theorem two_squares (r : Setoid V) (x z : V) (hv : spinVariance f = 1) :
    colourMean r (fun c => (f (c x) * f (c x)) * (f (c z) * f (c z))) =
      1 + (((∑ c, f c ^ 4) / q C) - 1) * linked r (x,z) := by
  have hq : 0 < q C := Nat.cast_pos.mpr Fintype.card_pos
  have hs := (div_eq_iff hq.ne').mp hv
  rw [one_mul] at hs
  have ht : ∑ c, (f c * f c - 1) = 0 := by
    rw [sum_sub_distrib,hs]
    simp [q]
  have he := colour_pair r x z (fun c => f c * f c - 1) (fun c => f c * f c) ht
  simp only [sub_mul,one_mul,sum_sub_distrib,hs,sub_div,div_self hq.ne'] at he
  have hj := one_colour r z (fun c => f c * f c)
  change _ = spinVariance f at hj
  rw [hv] at hj
  have hx : ∀ a : ℝ, a * a * (a * a) = a^4 := by intro a; ring
  rw [show ∑ c, f c * f c * (f c * f c) = ∑ c, f c ^ 4 from sum_congr rfl (fun c _ => hx _)] at he
  unfold colourMean at *
  rw [colour_sum_sub,sub_div,hj] at he
  linarith

private theorem four_paired (hf : ∑ c, f c = 0) (hv : spinVariance f = 1) (hy : r x y) :
    colourMean r (fun c => f (c x) * f (c y) * f (c z) * f (c w)) =
      (1 + (((∑ c, f c ^ 4) / q C) - 1) * linked r (x,z)) * linked r (z,w) := by
  by_cases hw : r z w
  · rw [show linked r (z,w) = 1 by simp [linked,hw],mul_one,← two_squares _ _ _ hv]
    apply colour_congr
    intro c hc
    rw [Setoid.ker_def.mp (hc hy),Setoid.ker_def.mp (hc hw),mul_assoc]
  rw [show linked r (z,w) = 0 by simp [linked,hw],mul_zero]
  by_cases hz : r x z
  · have hx : ¬ r w x := fun h => hw (r.trans' (r.symm' hz) (r.symm' h))
    rw [← four_isolated hf hx (fun h => hx (r.trans' h (r.symm' hy))) (mt r.symm' hw)]
    exact colour_congr fun _ _ => by ring
  rw [← four_isolated hf (mt r.symm' hz) (fun h => hz (r.trans' hy (r.symm' h))) hw]
  exact colour_congr fun _ _ => by ring

/-- A lower bound using two of the three possible pairings. -/
theorem colour_four (r : Setoid V) (x y z w : V) (hf : ∑ c, f c = 0)
    (hv : spinVariance f = 1) {b : ℝ} (hb : 0 ≤ b) (hb' : b ≤ 1)
    (hm : 1 + b ≤ (∑ c, f c^4) / q C) :
    linked r (x,y) * linked r (z,w) + b * (linked r (x,z) * linked r (y,w)) ≤
      colourMean r (fun c => f (c x) * f (c y) * f (c z) * f (c w)) := by
  have pos (a : V × V) : 0 ≤ ((∑ c, f c ^ 4) / q C - 1) * linked r a :=
    mul_nonneg (by linarith) (linked_mem r a).1
  by_cases hy : r x y
  · rw [four_paired hf hv hy,show linked r (x,y) = 1 by simp [linked,hy],one_mul]
    by_cases hz : r x z
    · have ha : r y w ↔ r z w :=
        ⟨fun h => r.trans' (r.symm' hz) (r.trans' hy h),
         fun h => r.trans' (r.symm' hy) (r.trans' hz h)⟩
      rw [show linked r (x,z) = 1 by simp [linked,hz],show linked r (y,w) = linked r (z,w)
        by simp [linked,ha],one_mul,mul_one,← one_add_mul]
      exact mul_le_mul_of_nonneg_right (by linarith) (linked_mem _ _).1
    simp [linked,hz]
  rw [show linked r (x,y) = 0 by simp [linked,hy],zero_mul,zero_add]
  by_cases hz : r x z
  · rw [show linked r (x,z) = 1 by simp [linked,hz],one_mul,
      colour_congr (G := fun c => f (c x) * f (c z) * f (c y) * f (c w)) (by intros; ring),
      four_paired hf hv hz]
    exact mul_le_mul_of_nonneg_right (hb'.trans (le_add_of_nonneg_right (pos _)))
      (linked_mem _ _).1
  rw [show linked r (x,z) = 0 by simp [linked,hz],zero_mul,mul_zero]
  by_cases hw : r x w
  · rw [colour_congr (G := fun c => f (c x) * f (c w) * f (c y) * f (c z)) (by intros; ring),
      four_paired hf hv hw]
    exact mul_nonneg (add_nonneg zero_le_one (pos _)) (linked_mem _ _).1
  rw [four_isolated hf hy hz hw]

namespace Model

variable (P : Model V E) (r : Setoid V) (T : Finset E) [DecidableEq C]

theorem spin_three (hc : P.q = Potts.q C) (x y z : V)
    (hf : ∑ c, f c = 0) (hg : ∑ c, g c = 0) (hh : ∑ c, h c = 0) :
    P.spinMean r T (fun c => f (c x) * g (c y) * h (c z)) =
    ((∑ c, f c * g c * h c) / Potts.q C) *
      P.mean r T (fun ω => P.connect r (x,y) ω * P.connect r (x,z) ω) := by
  rw [edwards_sokal _ _ _ hc,← mean_mul]
  exact P.mean_congr _ _ fun _ _ => colour_three _ x y z hf hg hh

theorem spin_four [DecidableEq E] (hc : P.q = Potts.q C) (x y z w : V)
    (hf : ∑ c, f c = 0) (hv : spinVariance f = 1) {b : ℝ} (hb : 0 ≤ b) (hb' : b ≤ 1)
    (hm : 1 + b ≤ (∑ c, f c^4) / Potts.q C) :
    P.prob r T (x,y) * P.prob r T (z,w) + b * (P.prob r T (x,z) * P.prob r T (y,w)) ≤
      P.spinMean r T (fun c => f (c x) * f (c y) * f (c z) * f (c w)) := by
  rw [edwards_sokal _ _ _ hc]
  refine (add_le_add (P.association _ _ (P.connect_mono _ _) (P.connect_mono _ _))
    (mul_le_mul_of_nonneg_left (P.association _ _ (P.connect_mono _ _)
      (P.connect_mono _ _)) hb)).trans ?_
  rw [← mean_mul,← mean_add]
  exact P.mean_mono _ _ fun _ _ => colour_four _ x y z w hf hv hb hb' hm

end Model

end Quench.FK
