import Kpz.YangianBoundary.WardState
import Kpz.YangianBoundary.CanonicalDecay

/-!
# The errors in the finite-volume sum rule decay exponentially

The near and far end observables have norms and support sizes
independent of the interval length. Canonical decay separates them
from the opposite half of the charge. Ordinary decay then truncates
the two halves to adjacent segments in the bulk.
-/

noncomputable section

open Matrix Finset Filter Topology Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open Kpz.ThermalState Kpz.ThermalHierarchy
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.Yangian.BoundaryRow

open Periodic Kpz.Experiment

variable {N d L : ℕ} [NeZero d] {G : LieAlg N} {V : Rep G (Fin d)}
    (Q : RationalSquare V) (v : Fin N → ℝ) (μ : ℝ)

variable (x : Flows)

lemma open_segment_mean [NeZero L] (a b : ℕ) :
    gibbs (interaction Q (plain L) x) 1 (segmentSpin (V.act v) a b) = 0 := by
  rw [segmentSpin,gibbs_sum]
  exact sum_eq_zero fun i _ =>
    gibbs_equivariant (plain_comm Q x) (locL i) (fun _ _ => total_ad _ _ _) v 1

lemma open_zero_sum [NeZero L] :
    ∑ i : Fin L, openTerms Q v 0 x i = interaction Q (plain L) x := by
  rw [open_sum,openH,field,neg_zero,zero_smul,zero_add]

theorem center_error :
    ∃ C ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ ∀ (n : ℕ) [NeZero n],
      let H := interaction Q (plain (n*32)) x
      let q := V.act v
      |(gibbs H 1 (crossing q 0 (n*16) (n*32))).re -
       (gibbs H 1 (crossing q (n*12) (n*16) (n*20))).re| ≤
        C * ((n:ℝ)^2 * ρ^n) := by
  obtain ⟨C,ρ,hc,hp,hr,he⟩ := FiniteRange.exponential (Nat.succ_pos (Plan.depth 1 x))
    (Plan.ceiling_nonneg Q v 0 0 x 1)
  let q := V.act v
  refine ⟨2*C*(‖q‖*32)^2,ρ,hp,hr,?_⟩
  intro n _
  let L := n*32
  let H := interaction Q (plain L) x
  have hu := open_range Q v 0 L x (T:=0) (by simp)
  have h {a b i j : ℕ} (hi : i ≤ L) (hb : b+n ≤ i) :
      ‖gibbs H 1 (segmentSpin q a b * segmentSpin q i j)‖ ≤
        C * ρ^n * (‖q‖*L)^2 := by
    have hh := he hu (segmentSpin_before q a b) (segmentSpin_after q i j) hi
    rw [open_zero_sum,connected,open_segment_mean,zero_mul,sub_zero] at hh
    rw [sq,← mul_assoc]
    refine hh.trans ?_
    gcongr C * ?_ * ?_ * ?_
    · exact pow_le_pow_of_le_one hp.le hr.le (by omega)
    · exact segmentSpin_norm ..
    · exact segmentSpin_norm ..
  dsimp only
  rw [← Complex.sub_re,crossing_split _ (Nat.zero_le (n*12)) (by omega : n*12 ≤ n*16)
    (by omega : n*16 ≤ n*20) (by omega : n*20 ≤ n*32),gibbs_add,gibbs_add,add_assoc,
    add_sub_cancel_left]
  refine (Complex.abs_re_le_norm _).trans ((norm_add_le ..).trans ((add_le_add
    (h (a:=0) (b:=n*12) (i:=n*16) (j:=n*32) (by unfold L; omega) (by omega))
    (h (a:=n*12) (b:=n*16) (i:=n*20) (j:=n*32) (by unfold L; omega) (by omega))).trans_eq ?_))
  unfold L q
  push_cast
  ring

theorem ward_error :
    ∃ C ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ ∀ (n : ℕ) [NeZero n], width x+2 ≤ n →
      let L := n*32
      let H := interaction Q (plain L) x
      let q := V.act v
      |deriv (edgeCurve Q v x q L) 0 -
        -(G.Cadj/2) * (gibbs H 1 (crossing q 0 (n*16) L)).re| ≤
        C * ((n:ℝ) * ρ^n) := by
  obtain ⟨C,ρ,hc,hp,hr,he⟩ := FiniteRange.canonical_decay (Nat.succ_pos (Plan.depth 1 x))
    (Plan.ceiling_nonneg Q v 0 0 x 1) (width x+1)
  let q := V.act v
  let F := ‖face Q (width x+1) x q‖
  let D := farCost Q x q
  refine ⟨C*‖q‖*32*(D+F),ρ,hp,hr,?_⟩
  intro n _ hn
  let L := n*32
  let H := interaction Q (plain L) x
  have hu := open_range Q v 0 L x (T:=0) (by simp)
  have hl : width x + 2 ≤ L := by unfold L; omega
  have h {a b i j : ℕ} {Y : Obs d L} {K : ℝ} (hd : n ≤ b-a) (hy : ‖Y‖ ≤ K)
      (hs : (Before a (segmentSpin (L:=L) q i j) ∧ After b Y ∧ L ≤ b+(width x+1)) ∨
        (After b (segmentSpin (L:=L) q i j) ∧ Before a Y ∧ a ≤ width x+1)) :
      ‖canonical H (segmentSpin q i j) Y‖ ≤ C * ρ^n * (‖q‖*L) * K := by
    have hh := he hu (a:=a) (b:=b) (by omega) hs
    rw [open_zero_sum] at hh
    have hk := (norm_nonneg _).trans hy
    refine hh.trans ?_
    gcongr C * ?_ * ?_ * ?_
    · exact pow_le_pow_of_le_one hp.le hr.le hd
    · exact segmentSpin_norm ..
  let i : Fin L := ⟨n*16,by unfold L; omega⟩
  have h₁ := h (i:=0) (j:=n*16) (a:=n*16) (b:=L-width x) (by unfold L; omega)
    (far_norm Q hl q) (Or.inl ⟨segmentSpin_before q 0 (n*16),far_after Q hl q,by omega⟩)
  have h₂ := h (i:=n*16) (j:=L) (a:=width x+1) (b:=n*16) (by omega)
    (face_norm Q (L:=L) (by omega : width x < L) q)
    (Or.inr ⟨segmentSpin_after q (n*16) L,face_before Q (by omega) q,le_rfl⟩)
  dsimp only
  rw [ward_identity Q v x i,add_sub_cancel_left]
  refine (abs_add_le ..).trans ((add_le_add ((Complex.abs_re_le_norm _).trans h₁)
    ((Complex.abs_re_le_norm _).trans h₂)).trans_eq ?_)
  unfold D F L
  push_cast
  ring

end Kpz.Yangian.BoundaryRow
