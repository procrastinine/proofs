import Kpz.ThermalPressure.CarriedSpin

/-!
# Exact identification of the incoming spin on a reflected row
-/

noncomputable section

open Matrix Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.ThermalDefect
open Kpz.ThermalState Kpz.Rows.Finite Filter Metric
open scoped Matrix.Norms.Operator ContDiff Kronecker MatrixOrder ComplexOrder Topology

namespace Kpz.ThermalPressure

open Kpz.Yangian.Thermodynamic
variable {d n : ℕ} [NeZero d] {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]


open Kpz.Yangian.Cells Kpz.Yangian.Periodic Kpz.Yangian.Cells.Displacement
open Kpz.ThermalHierarchy Kpz.Yangian.BoundaryRow Kpz.Experiment Finset
variable {N m L : ℕ} [NeZero m] [NeZero L] {G : LieAlg N} {V : LaxFamily.Rep G (Fin d)}
    (Q : RationalSquare V) (v : Fin N → ℝ) {c : Flows} {t : ℝ}
open Fin.NatCast
variable (hc : width c + 1 ≤ m)

omit [NeZero m] [NeZero d] in
lemma reflected_walk (q : One d) (hm : m < L) (z : ℝ) :
    siteHom (Fin d) (Cfg d L) (permutation Fin.revPerm
      (carry Q (Plan.segment L ordinaryPlan (L-m) L) (fun _ => loc 0 q) z)) =
    exchangeAt (0 : Fin L).rev * transported Q L m q z * exchangeAt (0 : Fin L).rev := by
  induction m with
  | zero =>
    rw [Nat.sub_zero,Plan.segment_empty,carry_nil,
      show permutation Fin.revPerm (loc (0:Fin L) q) = loc (0:Fin L).rev q from
        permute_loc _ _ _, transported,walk_zero,Ad,conjTranspose_one,one_mul,mul_one,
      exchangeAt_move,Matrix.mul_assoc,exchangeAt_square,mul_one]
  | succ m ih =>
    let j : Fin L := ⟨L-(m+1),by omega⟩
    have hj : 0 < j.val := by dsimp [j]; omega
    have hk : j.val.succ = L-m := by dsimp [j]; omega
    have hjr : j.rev = (0:Fin L) + (m : Fin L) := by
      apply Fin.ext
      rw [Fin.val_rev,zero_add,Fin.val_natCast,Nat.mod_eq_of_lt (by omega)]
      dsimp [j]
      omega
    have he : Plan.segment L ordinaryPlan (L-(m+1)) L =
        ordinaryLetter j hj :: Plan.segment L ordinaryPlan (L-m) L := by
      rw [← Plan.segment_split L ordinaryPlan (Nat.le_succ j.val) (by omega),ordinary_single j hj,hk]
      rfl
    have ht : transported Q L (m+1) q z = Q.placed j.rev z * transported Q L m q z *
        thA j.rev ((Q.R z)ᴴ) := by
      rw [transported,walk_last,← hjr,Ad_mul,Ad,Q.placed_star]
      rfl
    rw [he,carry_cons,ordinary_gate,pair_star,map_mul,map_mul,map_mul,map_mul,
      ih (by omega),reflected_pair,reflected_pair,ht]
    simp only [ordinaryLetter,RationalSquare.placed,← Matrix.mul_assoc]
    have hswap (A : register d L) (p : Fin L) : exchangeAt p * (exchangeAt p * A) = A := by
      rw [← Matrix.mul_assoc,exchangeAt_square,one_mul]
    simp only [Matrix.mul_assoc,hswap]

omit [NeZero m] in
lemma far_segment (q : One d) (hm : m + 2 ≤ L) (hh : width c ≤ m) :
    far Q L c q =
      coefficients c (carry Q (Plan.segment L ordinaryPlan (L-m) L) (fun _ => loc 0 q)) := by
  have he : plain L =
      Plan.segment L ordinaryPlan 0 (L-m) ++ Plan.segment L ordinaryPlan (L-m) L :=
    (Plan.segment_split L ordinaryPlan (Nat.zero_le _) (Nat.sub_le ..)).symm
  have hd := plain_sites L
  rw [he] at hd
  have ht : m ≤ ordinary (Plan.segment L ordinaryPlan (L-m) L) := by
    simpa only [mul_one] using Plan.many (S:=ordinaryPlan) (R:=m) (L:=L) ordinary_spacing
      (by simp [ordinaryPlan] : ordinaryPlan L ≠ none) le_rfl le_rfl (by omega)
  rw [BoundaryRow.far,coefficients,coefficients,he]
  refine sum_congr rfl fun i hi => ?_
  have hc := truncate Q hd (f:=fun _ => loc 0 q) contDiff_const
    (fun j hj _ B => loc_comm (show (0:Fin L) ≠ j from
      fun h => not_probe _ (h.symm ▸ hj)) q B)
    (show i < ordinary (Plan.segment L ordinaryPlan (L-m) L) from
      by have := width_le.mp hh i hi; omega)
  exact congrArg (fun X => c i • X) (hc i le_rfl)

omit [NeZero m] in
lemma shifted_far (q : One d) (hm : m+2 ≤ L) (hh : width c ≤ m) :
    siteHom (Fin d) (Cfg d L) (permutation Fin.revPerm (far Q L c q)) =
      coefficients c (transported Q L m q) := by
  let U := exchangeAt (d:=d) (0:Fin L).rev
  let P := permutation (d:=d) (L:=L) Fin.revPerm
  let S := siteHom (Fin d) (Cfg d L)
  let T := ((LinearMap.mulRight ℂ U).comp (LinearMap.mulLeft ℂ U)).restrictScalars ℝ
  let W := (S.toLinearMap.comp P.toLinearMap).restrictScalars ℝ
  let F := carry Q (Plan.segment L ordinaryPlan (L-m) L) (fun _ => loc 0 q)
  have he : W (far Q L c q) = T (coefficients c (transported Q L m q)) := by
    rw [far_segment Q q hm hh,← coefficients_map c
      (show Smooth F from smooth_carry Q _ contDiff_const) W,
      ← coefficients_map c (smooth_transported Q m q) T]
    exact congrArg (coefficients c) (funext (reflected_walk Q q (show m < L by omega)))
  have ht : Commute (S (P (far Q L c q))) U :=
    commute_siteHom_thA (fun a b => by
      rw [show P (far Q L c q) = permutation Fin.revPerm (far Q L c q) from rfl]
      have hf := far_after Q (show width c+2 ≤ L by omega) q
      rw [← show permutation Fin.revPerm (loc (0:Fin L) (eu a b)) =
        loc (0:Fin L).rev (eu a b) from permute_loc _ _ _]
      exact ((commute_separate (loc_before _ _) (hf.weaken (by simp;omega))).symm.map _)) _
  let X := coefficients c (transported Q L m q)
  change S (P (far Q L c q)) = U * X * U at he
  have hu : U*U = 1 := exchangeAt_square _
  have hz := congrArg (fun Z => U * Z * U) he
  rw [← ht.eq,Matrix.mul_assoc _ U U,hu,mul_one,← Matrix.mul_assoc U (U*X),
    ← Matrix.mul_assoc U U,hu,one_mul,Matrix.mul_assoc X U,hu,mul_one] at hz
  exact hz

omit [NeZero d] in
lemma inCell_transported (q : One d) (z : ℝ) :
    inCell (0:Fin L) (transported Q m m q z) = transported Q (m*L) m q z := by
  rw [transported,Ad,map_mul,map_mul,inCell_star,inCell_walk,base_zero,transported,Ad]
  rw [inCell,Cells.extend_aux]

lemma carried_at_cell (q : One d) (hm : m+2 ≤ m*L) (hh : width c ≤ m) :
    groupedReflection m L (far Q (m*L) c q) =
      loc (0:Fin L) (firstMap Q m c ((-Complex.I) • q)) := by
  let T := (inCell (α:=Fin d) (d:=d) (m:=m) (0:Fin L)).toLinearMap.restrictScalars ℝ
  have he : coefficients c (transported Q (m*L) m q) =
      inCell (0:Fin L) (coefficients c (transported Q m m q)) := by
    rw [show transported Q (m*L) m q = (fun t => T (transported Q m m q t)) from
      funext (fun t => (inCell_transported Q q t).symm)]
    exact coefficients_map c (smooth_transported Q m q) T
  have hg := shifted_far Q q hm hh
  rw [he,moved_coefficient Q hh,inCell,Cells.extend_site] at hg
  rw [groupedReflection,siteHom_injective (α:=Fin d) hg,
    placeCell_apply,AlgEquiv.apply_symm_apply]

theorem leftTerm_response (hc : width c + 1 ≤ m) (n : ℕ) :
    Q.leftTerm v c m n =
      loc (0:Fin (edges n+1)) (firstMap Q m c ((-Complex.I) • V.act v)) := by
  apply carried_at_cell Q _ _ (by omega)
  have := Nat.mul_le_mul_left m (show 3 ≤ edges n+1 by unfold edges; omega)
  omega

end Kpz.ThermalPressure
