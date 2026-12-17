import Kpz.YangianEnergy.OpenComparison

/-!
# The open and periodic limits of the crossing moment

The two spin intervals exchange places under reflection. They commute
since they have disjoint support. The exponential bound for a change at
the ends therefore applies to the same observable on both chains, even
though its norm grows quadratically with the volume.
-/

noncomputable section

open Fin.NatCast
open Matrix Finset Filter Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open Kpz.Setting Kpz.Singlet Kpz.ThermalState Kpz.ThermalTransport Kpz.ThermalHierarchy
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexConjugate Kronecker

namespace Kpz.Yangian

namespace BoundaryRow

open Periodic Cells

variable {N d L : ℕ} {G : LieAlg N} {V : Rep G (Fin d)}
    (Q : RationalSquare V)

variable [NeZero d] {m n : ℕ} [NeZero m] {x : Flows}

omit [NeZero d] in
lemma reflected_segment (q : One d) {a b a' b' : ℕ} (ha : a+b' = L) (hb : b+a' = L) :
    permutation Fin.revPerm (segmentSpin (L := L) q a b) = segmentSpin q a' b' := by
  rw [segmentSpin,segmentSpin,map_sum]
  refine sum_bij' (fun i _ => i.rev) (fun i _ => i.rev) ?_ ?_ (fun i _ => Fin.rev_rev _)
    (fun i _ => Fin.rev_rev _) (fun i _ => permute_loc _ _ _)
  all_goals
    intro i hi
    obtain ⟨_,hl,hr⟩ := mem_filter.mp hi
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rw [Fin.val_rev]
    omega

lemma reflected_crossing (q : One d) {a b j : ℕ} (ha : a+b = L) (hj : j+j = L) :
    permutation Fin.revPerm (crossing (L := L) q a j b) = crossing q a j b := by
  rw [crossing,map_mul,reflected_segment q ha hj,
    reflected_segment q hj (show b+a = L by omega)]
  exact (commute_separate (segmentSpin_before _ _ _) (segmentSpin_after _ _ _)).symm.eq

lemma crossing_error (hx : width x ≤ m) :
    ∃ C ρ : ℝ, 0 < C ∧ 0 < ρ ∧ ρ < 1 ∧ ∀ (q : One d) (n : ℕ) [NeZero n],
      let X := crossing (L := m*(n*32)) q (m*(n*12)) (m*(n*16)) (m*(n*20))
      ‖gibbs (interaction Q (plain (m*(n*32))) x) 1 X -
        gibbs (Q.flow (m*(n*32)) x) 1 X‖ ≤ C * ρ^n * (‖q‖ * (m*(n*32) : ℕ))^2 := by
  obtain ⟨C,ρ,hc,hp,hr,h⟩ := open_comparison Q hx
  refine ⟨C,ρ,hc,hp,hr,?_⟩
  intro q n _ X
  have hn := NeZero.pos n
  have he : permutation Fin.revPerm X = X := reflected_crossing q (by ring) (by ring)
  have hf : groupedReflection m (n*32) X =
      crossing (cellSpin q m) (n*12) (n*16) (n*20) := by
    rw [groupedReflection,he]
    exact crossing_grouped q _ _ _
  have hm : m ≤ m*n := Nat.le_mul_of_pos_right _ hn
  have hh : n ≤ m*n := Nat.le_mul_of_pos_left _ (NeZero.pos _)
  have ha : After (m+n) X := by
    unfold X crossing
    simp only [← Nat.mul_assoc]
    exact ((segmentSpin_after _ _ _).weaken (by omega)).mul
      ((segmentSpin_after _ _ _).weaken (by omega))
  have hb : Before (n*32-n) (groupedReflection m (n*32) X) := by
    rw [hf,crossing]
    exact ((segmentSpin_before _ _ _).weaken (by omega)).mul
      ((segmentSpin_before _ _ _).weaken (by omega))
  have ha' : After n (groupedReflection m (n*32) X) := by
    rw [hf,crossing]
    exact ((segmentSpin_after _ _ _).weaken (by omega)).mul
      ((segmentSpin_after _ _ _).weaken (by omega))
  have hs := h (by omega : 4 ≤ n*32) (by rw [← Nat.mul_assoc]; omega) ha hb ha'
  rw [he] at hs
  exact hs.trans (mul_le_mul_of_nonneg_left (crossing_norm ..) (by positivity))

end BoundaryRow

namespace RationalSquare

open Periodic BoundaryRow

variable {N d : ℕ} [NeZero d] {G : LieAlg N} {V : Rep G (Fin d)} (Q : RationalSquare V)
    (v : Fin N → ℝ)

def openMoment (x : Flows) (n : ℕ) : ℝ :=
  if hn : n = 0 then 0 else
    let _ : NeZero n := ⟨hn⟩
    (gibbs (BoundaryRow.interaction Q (plain (n*32)) x) 1
      (crossing (V.act v) (n*12) (n*16) (n*20))).re

omit [NeZero d] in
lemma openMoment_explicit {n L : ℕ} [NeZero n] [NeZero L] (x : Flows) (hl : n*32 = L) :
    Q.openMoment v x n =
      (gibbs (BoundaryRow.interaction Q (plain L) x) 1
        (crossing (V.act v) (n*12) (n*16) (n*20))).re := by
  subst L
  rw [openMoment,dite_eq_right (NeZero.ne n)]

lemma openMoment_limit {m : ℕ} [NeZero m] {x : Flows} (hx : width x ≤ m) :
    Tendsto (fun n => Q.openMoment v x (m*n)) atTop (𝓝 (Q.moment v x)) := by
  obtain ⟨C,ρ,hc,hp,hr,h⟩ := crossing_error Q hx
  have h0 := (tendsto_pow_const_mul_const_pow_of_lt_one 2 hp.le hr).const_mul
    (C * (‖V.act v‖ * m * 32)^2)
  rw [mul_zero] at h0
  have hs : Tendsto (fun n => Q.openMoment v x (m*n) - Q.ringMoment v x (m*n))
      atTop (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simp only [sub_zero]
    refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ h0
    filter_upwards [eventually_gt_atTop 0] with n hn
    let _ : NeZero n := ⟨hn.ne'⟩
    rw [Real.norm_eq_abs,Q.openMoment_explicit v _ (Nat.mul_assoc m n 32),
      Q.ringMoment_explicit v _ (Nat.mul_assoc m n 32),
      Nat.mul_assoc m n 12,Nat.mul_assoc m n 16,Nat.mul_assoc m n 20,← Complex.sub_re]
    refine (Complex.abs_re_le_norm _).trans ((h (V.act v) n).trans ?_)
    simp only [Nat.cast_mul,Nat.cast_ofNat]
    exact le_of_eq (by ring)
  simpa only [sub_add_cancel,zero_add] using hs.add (Q.moment_limit v hx)

/-- Open spectral rows and periodic charges give the same bulk spin moment. -/
theorem open_moment_limit (x : Flows) :
    Tendsto (fun n : ℕ =>
      let _ : NeZero n.factorial := ⟨(Nat.factorial_pos n).ne'⟩
      (gibbs (BoundaryRow.interaction Q (plain (n.factorial*32)) x) 1
      (crossing (V.act v) (n.factorial*12) (n.factorial*16) (n.factorial*20))).re)
      atTop (𝓝 (Q.moment v x)) := by
  have ht := factorial_subsequence (Q.openMoment_limit v (Nat.le_succ (width x)))
  refine ht.congr' (.of_forall fun n => ?_)
  rw [openMoment,dite_eq_right (Nat.factorial_pos n).ne']

end RationalSquare
end Kpz.Yangian
