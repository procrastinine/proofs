import Kpz.YangianRange.Doubling

/-!
# The direct sum of the Lie actions of two intervals

The sum of all translates of an on-site matrix preserves Lie brackets
and adjoints. Its two restrictions to disjoint intervals therefore
give another representation of the root brackets, with unchanged
structure constants and weights.
-/

noncomputable section

open Matrix Finset Filter Topology Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open Kpz.ThermalState
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.Yangian.Range

open Kpz.Setting Block

variable {N d m n L r o : ℕ} [NeZero d] {G : LieAlg N} {V : Rep G (Fin d)}

namespace Coproduct

variable {I J : Type*} [Fintype I] [Fintype J]

def spin (d n : ℕ) : One d →ₗ[ℂ] Obs d n where
  toFun X := sumSpin X n
  map_add' X Y := by simp only [sumSpin,loc_add,sum_add_distrib]
  map_smul' z X := by simp only [sumSpin,loc_smul,Finset.smul_sum,RingHom.id_apply]

omit [NeZero d] in
lemma spin_apply (X : One d) (n : ℕ) : spin d n X = sumSpin X n := rfl

omit [NeZero d] in
lemma spin_ad (X Y : One d) (n : ℕ) :
    adM (spin d n X) (spin d n Y) = spin d n (adM X Y) := by
  simp only [spin_apply,sumSpin,map_sum,total_ad]

omit [NeZero d] in
lemma spin_star (X : One d) (n : ℕ) : (spin d n X)ᴴ = spin d n Xᴴ := by
  simp only [spin_apply,sumSpin,conjTranspose_sum,conjTranspose_loc]

def combined (d m n : ℕ) [NeZero d] : One d →ₗ[ℂ] One (doubleDim d (m+n)) where
  toFun X := pair (front m n (spin d m X)) (back m n (spin d n X))
  map_add' X Y := by simp only [map_add,pair_add]
  map_smul' z X := by simp only [map_smul,pair_smul,RingHom.id_apply]

lemma combined_apply (X : One d) (m n : ℕ) :
    combined d m n X = pair (front m n (spin d m X)) (back m n (spin d n X)) := rfl

lemma combined_star (X : One d) (m n : ℕ) :
    (combined d m n X)ᴴ = combined d m n Xᴴ := by
  rw [combined_apply,combined_apply,pair_star,← spin_star,← spin_star X n]
  unfold front back
  rw [Kpz.Experiment.pad_adjoint,Kpz.Experiment.pad_adjoint]

lemma combined_ad (X Y : One d) (m n : ℕ) :
    adM (combined d m n X) (combined d m n Y) = combined d m n (adM X Y) := by
  rw [combined_apply,combined_apply,combined_apply,pair_ad,← spin_ad,← spin_ad X Y n]
  unfold front back
  rw [pad_ad (by omega),pad_ad (by omega)]

def joined (R : RootBrackets d J) (m n : ℕ) : RootBrackets (doubleDim d (m+n)) J where
  E i := combined d m n (R.E i)
  N := R.N
  anti := R.anti
  raise i j := by rw [combined_ad,R.raise,map_sum]; simp only [map_smul]
  mixed i j hij := by
    rw [combined_star,combined_ad,R.mixed i j hij,map_sum]
    simp only [map_add,map_smul,combined_star]

def rootSum (R : RootBrackets d J) (u : J → ℝ) (n : ℕ) : Obs d n :=
  RootBrackets.weighted u fun t => spin d n (R.F t) * spin d n (R.E t)

lemma joined_K (R : RootBrackets d J) (u : J → ℝ) (m n : ℕ) :
    (joined R m n).K u =
      pair (front m n (rootSum R u m)) (back m n (rootSum R u n)) := by
  simp only [RootBrackets.K,RootBrackets.block,RootBrackets.F,RootBrackets.weighted,
    rootSum,joined,combined_star]
  simp only [combined_apply,pair_mul,pair_smul,pair_sum,map_sum,
    map_smul,front_mul,back_mul]
lemma restrict_spin (m n : ℕ) (X : One d) :
    Restricts m (total (combined d m n X)) (spin d (m+n) X) := by
  rw [combined_apply,spin_apply X (m+n),split_spin]
  exact Restricts.total_pair (pad_before _ |>.weaken (by omega)) (pad_after _)

lemma restrict_pair (m n : ℕ) (X Y : One d) :
    Restricts m (combined d m n X ⊗ₖ combined d m n Y)
      (tensor (spin d m X) (spin d n Y)) := by
  rw [combined_apply,combined_apply,tensor_eq]
  exact Restricts.simple _ _ _ _ ((pad_before _).weaken (by omega)) (pad_after _)

lemma restrict_delta (R : RootBrackets d J) (u : J → ℝ) (m n : ℕ) :
    Restricts m ((joined R m n).deltaK u) (rootSum R u (m+n)) := by
  simp only [RootBrackets.deltaK,RootBrackets.F,joined,combined_star,RootBrackets.weighted,
    rootSum]
  refine Restricts.sum _ _ _ fun i _ => ?_
  exact ((restrict_spin m n _).mul (restrict_spin m n _)).scale _

lemma restrict_total (R : RootBrackets d J) (u v : J → ℝ) (m n : ℕ) :
    Restricts m (total (adM ((joined R m n).K u) ((joined R m n).K v)))
      (front m n (adM (rootSum R u m) (rootSum R v m)) +
        back m n (adM (rootSum R u n) (rootSum R v n))) := by
  rw [joined_K,joined_K,pair_ad]
  unfold front back
  rw [pad_ad (by omega),pad_ad (by omega)]
  exact Restricts.total_pair ((pad_before _).weaken (by omega)) (pad_after _)

def cross (R : RootBrackets d J) (u : J → ℝ) (m n : ℕ) : Obs d (m+n) :=
  RootBrackets.weighted u (fun i => tensor (spin d m (R.E i)) (spin d n (R.F i))) -
  RootBrackets.weighted u (fun i => tensor (spin d m (R.F i)) (spin d n (R.E i)))

lemma restrict_cross (R : RootBrackets d J) (u : J → ℝ) (m n : ℕ) :
    Restricts m ((joined R m n).skew u) (cross R u m n) := by
  simp only [RootBrackets.skew,RootBrackets.raised,RootBrackets.step,RootBrackets.F,joined,
    combined_star,RootBrackets.weighted,cross,map_sum,map_smul,flip_kron]
  apply Restricts.sub
  · exact Restricts.sum _ _ _ fun _ _ => (restrict_pair _ _ _ _).scale _
  exact Restricts.sum _ _ _ fun _ _ => (restrict_pair _ _ _ _).scale _

theorem coproduct {R : RootBrackets d J} {u v : J → ℝ}
    (hu : R.Weight u) (hv : R.Weight v) (m n : ℕ) :
    adM (rootSum R u (m+n)) (rootSum R v (m+n)) + adM (cross R u m n) (cross R v m n) =
      front m n (adM (rootSum R u m) (rootSum R v m)) +
      back m n (adM (rootSum R u n) (rootSum R v n)) := by
  have h := ((restrict_delta R u m n).ad (restrict_delta R v m n)).add
    ((restrict_cross R u m n).ad (restrict_cross R v m n))
  rw [RootBrackets.coproduct (R:=joined R m n) (u:=u) (v:=v) hu hv] at h
  exact h.out.symm.trans (restrict_total R u v m n).out

end Coproduct
end Kpz.Yangian.Range
