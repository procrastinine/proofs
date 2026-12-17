import Kpz.YangianRange.TraceFree
import Kpz.YangianEnergy.Flows

/-!
# Spanning the invariant finite-range commutant

Suppose a family of conserved densities attains each width. Subtract
the multiple with the same highest component, then use a shorter
interval and repeat. The result identifies the original interaction
on every sufficiently long open interval, up to two fixed end terms.
-/

noncomputable section

open Matrix Finset Filter Topology Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open Kpz.ThermalState
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.Yangian.Range

open Kpz.Setting Block

variable {N d m n L o : ℕ} [NeZero d] {G : LieAlg N} {V : Rep G (Fin d)}

open Kpz.ThermalHierarchy Periodic

variable {h : Obs d 2} {D : ∀ n, Obs d (n+2)} {F : ∀ L, Obs d L}

structure ConservedFamily (V : Rep G (Fin d)) (h : Obs d 2)
    (D : ∀ n, Obs d (n+2)) : Prop where
  spin : ∀ n, SpinInvariant V (D n)
  herm : ∀ n, (D n)ᴴ = D n
  top : ∀ n, topPart (D n) ≠ 0
  conserved : ∀ n, InteriorCommutes (interval (D n)) (interval h)

/-- Open translates with the scalar energy removed term by term. -/
def combination (D : ∀ n, Obs d (n+2)) (L : ℕ) : Flows →ₗ[ℝ] Obs d L :=
  Finsupp.linearCombination ℝ (fun n => interval (traceFree (D n)) L)

lemma combination_sum (D : ∀ n, Obs d (n+2)) (L : ℕ) (c : Flows) :
    combination D L c = ∑ n ∈ c.support, c n • interval (traceFree (D n)) L := rfl

lemma combination_single (D : ∀ n, Obs d (n+2)) (L m : ℕ) (t : ℝ) :
    combination D L (Finsupp.single m t) = t • interval (traceFree (D m)) L := by
  simp [combination]

lemma width_extend {c : Flows} (hw : width c ≤ m+1) (t : ℝ) :
    width (c + Finsupp.single m t) ≤ m+2 := by
  refine width_le.mpr fun n hn => ?_
  by_cases h : n = m
  · omega
  have h' : n ∈ c.support := by
    simpa only [Finsupp.mem_support_iff,Finsupp.add_apply,Finsupp.single_eq_of_ne h,add_zero]
      using hn
  exact (width_le.mp hw n h').trans (by omega)

namespace ConservedFamily

variable (B : ConservedFamily V h D) (hi : SpinInvariant V h) (r : Rigid V (topPart h))

include B hi r

theorem highest_ratio {A : Obs d (m+2)} (ha : Represents V A F) (hh : Aᴴ = A)
    (hc : InteriorCommutes F (interval h)) :
    ∃ t : ℝ, topPart A = (t:ℂ) • topPart (D m) := by
  apply hermitian_ratio (topPart_herm hh) (topPart_herm (B.herm m)) (B.top m)
  exact r.proportional (topPart_full A) (spin_top ha.spin) (ha.balanced hi hc)
    (topPart_full (D m)) (spin_top (B.spin m))
    ((Represents.self (B.spin m)).balanced hi (B.conserved m)) (B.top m)

theorem reduce {A : Obs d (m+2)} (ha : Represents V A F) (hh : Aᴴ = A)
    (ht : ntr A = 0) (hc : InteriorCommutes F (interval h)) :
    ∃ (t : ℝ) (X : Obs d (m+1)), Xᴴ = X ∧ ntr X = 0 ∧
      Represents V X (fun L => F L - (t:ℂ) • interval (traceFree (D m)) L) ∧
      InteriorCommutes (fun L => F L - (t:ℂ) • interval (traceFree (D m)) L) (interval h) := by
  obtain ⟨t,he⟩ := B.highest_ratio hi r ha hh hc
  let Y := A - (t:ℂ) • traceFree (D m)
  have hy : topPart Y = 0 := by
    unfold Y topPart
    rw [map_sub,map_smul]
    change topPart A - (t:ℂ) • topPart (traceFree (D m)) = 0
    rw [traceFree_top,he,sub_self]
  refine ⟨t,shorter Y,shorter_herm ?_,?_,?_,hc.subtract (B.conserved m).traceFree t⟩
  · unfold Y
    rw [conjTranspose_sub,conjTranspose_smul,hh,traceFree_herm (B.herm m),Complex.star_def,
      Complex.conj_ofReal]
  · unfold Y
    rw [shorter_trace,ntr_sub,ntr_smul,traceFree_trace,ht,mul_zero,sub_zero]
  exact (ha.sub ((Represents.self (traceFree_spin (B.spin m))).smul t)).descend hy

theorem span {A : Obs d (m+1)} (ha : Represents V A F) (hh : Aᴴ = A)
    (ht : ntr A = 0) (hc : InteriorCommutes F (interval h)) :
    ∃ c : Flows, width c ≤ m+1 ∧ Ends (fun L => F L - combination D L c) := by
  induction m generalizing F with
  | zero =>
    have hz : A = 0 := by rw [scalar_one ha.spin,ht,zero_smul]
    refine ⟨0,by simp [width],ha.ends.congr ?_⟩
    exact Eventually.of_forall fun L => by rw [hz,interval_zero,map_zero]
  | succ m ih =>
    obtain ⟨t,X,hX,hT,hA,hC⟩ := B.reduce hi r ha hh ht hc
    obtain ⟨c,hw,he⟩ := ih hA hX hT hC
    refine ⟨c+Finsupp.single m t,width_extend hw t,he.congr ?_⟩
    refine Eventually.of_forall fun L => ?_
    rw [map_add,combination_single,Complex.coe_smul]
    abel

end ConservedFamily
end Kpz.Yangian.Range
