import Kpz.YangianBoundary.Homogeneous
import Kpz.YangianEnergy.Contact

/-!
# A row with a physical probe and a row with an auxiliary probe

Exchanging a physical site with an extra register turns the two-site
embedding into the usual Lax embedding. After reflection, the logarithmic
derivative of an ordinary prefix is therefore the transported insertion
used to define the periodic densities.
-/

noncomputable section

open Fin.NatCast
open Matrix Finset Filter Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open Kpz.Setting Kpz.Singlet Kpz.ThermalState Kpz.ThermalTransport Kpz.ThermalHierarchy
open scoped Topology InnerProductSpace Matrix.Norms.Operator ComplexConjugate Kronecker

namespace Kpz.Yangian.BoundaryRow

open Periodic

variable {N d L : ℕ} {G : LieAlg N} {V : Rep G (Fin d)}
    (Q : RationalSquare V)

lemma pair_exchange {p j : Fin L} (h : p ≠ j) (A : Two d) :
    siteHom (Fin d) (Cfg d L) (pair h A) =
    exchangeAt p * thA j A * exchangeAt p := by
  rw [sum_two A]
  simp only [map_sum, map_smul, pair_kron, thA_kron, map_mul, Finset.mul_sum,
    Finset.sum_mul, mul_smul_comm, smul_mul_assoc]
  simp only [← mul_assoc,exchangeAt_move]
  have he (X : One d) : Commute (siteHom (Fin d) (Cfg d L) (loc j X)) (exchangeAt p) :=
    commute_siteHom_thA (fun a b => loc_comm h.symm X (eu a b)) _
  simp only [mul_assoc, fun X => (he X).eq, ← mul_assoc (exchangeAt p) (exchangeAt p),
    exchangeAt_square, one_mul]

lemma reflected_pair {p j : Fin L} (h : p ≠ j) (A : Two d) :
    siteHom (Fin d) (Cfg d L) (permutation Fin.revPerm (pair h A)) =
    exchangeAt p.rev * thA j.rev A * exchangeAt p.rev := by
  rw [rename_pair Fin.revPerm.toEmbedding (permutation Fin.revPerm)
    (fun i B => permute_loc Fin.revPerm i B), pair_exchange]
  rfl

variable [NeZero L]

def ordinaryLetter (i : Fin L) (hi : 0 < i.val) : Letter (0 : Fin L) :=
  ⟨i,by intro e; subst i; simp at hi,0⟩

lemma ordinary_single (i : Fin L) (hi : 0 < i.val) :
    Plan.segment L ordinaryPlan i.val (i.val+1) = [ordinaryLetter i hi] := by
  rw [Plan.segment_one,Plan.slot,dite_eq_left ⟨hi,i.isLt⟩]
  rfl

lemma ordinary_gate (i : Fin L) (hi : 0 < i.val) (t : ℝ) :
    gate Q (ordinaryLetter i hi) t = pair (ordinaryLetter i hi).fresh (Q.R t) := by
  simp [gate,ordinaryLetter]

lemma ordinary_log (i : Fin L) (hi : 0 < i.val) (t : ℝ) :
    logarithm Q [ordinaryLetter i hi] t =
      pair (ordinaryLetter i hi).fresh (deriv Q.R t * (Q.R t)ᴴ) := by
  let F := pair (d := d) (ordinaryLetter i hi).fresh
  have he : row Q [ordinaryLetter i hi] = fun u => F (Q.R u) := by
    funext u
    rw [row_cons,row_nil,mul_one,ordinary_gate]
  have hh := iterated_linear (F.toLinearMap.restrictScalars ℝ) Q.smooth_R 1 t
  rw [iteratedDeriv_one,iteratedDeriv_one] at hh
  rw [logarithm,he]
  change deriv (fun t => F (Q.R t)) t * _ = _
  rw [show deriv (fun u => F (Q.R u)) t = F (deriv Q.R t) from hh, map_mul, pair_star]

lemma reflected_index (i : Fin L) (j : ℕ) (hj : j ≤ i.val) :
    (⟨i.val-j,by omega⟩ : Fin L).rev = i.rev + (j : Fin L) := by
  apply Fin.ext
  rw [Fin.val_rev,Fin.add_def]
  simp only [Fin.val_rev,Fin.val_natCast,Nat.mod_eq_of_lt (show j < L by omega),
    Nat.mod_eq_of_lt (show L - (i.val+1) + j < L by omega)]
  omega

lemma probe_progress (i : Fin L) (hi : 0 < i.val) (m : ℕ) (hm : m < i.val) (t : ℝ) :
    siteHom (Fin d) (Cfg d L) (permutation Fin.revPerm
      (carry Q (Plan.segment L ordinaryPlan (i.val-m) i.val)
        (logarithm Q [ordinaryLetter i hi]) t)) =
    exchangeAt (0 : Fin L).rev * Q.moved i.rev m t * exchangeAt (0 : Fin L).rev := by
  induction m with
  | zero =>
    rw [Nat.sub_zero,Plan.segment_empty,carry_nil,ordinary_log,reflected_pair,Q.moved_zero]
    rfl
  | succ m ih =>
    let j : Fin L := ⟨i.val-(m+1),by omega⟩
    have hj : 0 < j.val := by dsimp [j]; omega
    have hk : j.val.succ = i.val-m := by dsimp [j]; omega
    have hjr : j.rev = i.rev + ((m+1 : ℕ) : Fin L) := reflected_index i _ (by omega)
    have he : Plan.segment L ordinaryPlan (i.val-(m+1)) i.val =
        ordinaryLetter j hj :: Plan.segment L ordinaryPlan (i.val-m) i.val := by
      rw [← Plan.segment_split L ordinaryPlan (Nat.le_succ j.val) (by omega),ordinary_single j hj,hk]
      rfl
    rw [he,carry_cons,ordinary_gate,pair_star,map_mul,map_mul,map_mul,map_mul,
      ih (by omega),reflected_pair,reflected_pair,Q.moved_succ,Q.placed_star,← hjr]
    simp only [ordinaryLetter, RationalSquare.placed,← mul_assoc]
    have hswap (A : register d L) (p : Fin L) : exchangeAt p * (exchangeAt p * A) = A := by
      rw [← mul_assoc,exchangeAt_square,one_mul]
    simp only [mul_assoc,hswap]

end Kpz.Yangian.BoundaryRow
