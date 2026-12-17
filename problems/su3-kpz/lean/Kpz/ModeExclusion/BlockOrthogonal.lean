import Kpz.ModeExclusion.BlockPower

/-!
# Centered powers on separate blocks

In the trace state, disjoint intervals share only the identity
word. The estimate for a sum of cubic powers can therefore be
made uniform in the size of the observation window.
-/

noncomputable section
open Matrix Finset Filter Topology Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Fibre Kpz.Setting
open scoped InnerProductSpace ComplexConjugate

namespace Kpz.ModeExclusion.Microscopic

variable {d : ℕ} [NeZero d] {q r : Matrix (Fin d) (Fin d) ℂ} {x y : ℤ} {v w : Hs d}

open Kpz.Yangian Kpz.Yangian.Periodic Kpz.LaxFamily Kpz.ThermalState
variable {n k : ℕ}

variable {N i j t M : ℕ}
open Kpz.ModeExclusion.Microscopic.Interval

lemma block_separate {s t : Set ℤ} (hs : v ∈ HL s) (ht : w ∈ HL t)
    (hv : ⟪Setting.one,v⟫_ℂ = 0) (hd : Disjoint s t) :
    ⟪v,w⟫_ℂ = 0 := by
  rw [Setting.one,inner_ew_left] at hv
  apply inner_eq_zero_of
  intro z
  by_cases hz : z = 0
  · exact Or.inl (hz ▸ hv)
  by_contra! h
  have ha : SuppIn s z := by_contra fun hn => h.1 (hs z hn)
  have hb : SuppIn t z := by_contra fun hn => h.2 (ht z hn)
  exact hz (Finsupp.support_eq_empty.mp (Finset.eq_empty_iff_forall_notMem.mpr fun i hi =>
    Set.disjoint_left.mp hd (ha hi) (hb hi)))

def domain (N i : ℕ) := Iv (↑(i*N^2):ℤ) (N^2)

lemma domain_disjoint (hij : i ≠ j) (N : ℕ) : Disjoint (domain N i) (domain N j) := by
  rw [Set.disjoint_left]
  intro x hi hj
  simp only [domain,Iv,Set.mem_ofPred_eq] at hi hj
  rcases lt_or_gt_of_ne hij with h|h
  · have h' := Nat.mul_le_mul_right (N^2) (Nat.succ_le_of_lt h)
    rw [Nat.succ_mul] at h'
    omega
  · have h' := Nat.mul_le_mul_right (N^2) (Nat.succ_le_of_lt h)
    rw [Nat.succ_mul] at h'
    omega

lemma block_mem (q : Matrix (Fin d) (Fin d) ℂ) (N i k : ℕ) :
    blockPower q N i k ∈ HL (domain N i) :=
  Submodule.smul_mem _ _ (emb_mem _ _)

lemma center_mem (q : Matrix (Fin d) (Fin d) ℂ) (N i k : ℕ) :
    blockCenter q N i k ∈ HL (domain N i) :=
  Submodule.sub_mem _ (block_mem q N i k) (Submodule.smul_mem _ _ (one_mem_HL _))

lemma center_disjoint (hij : i ≠ j) (N k l : ℕ) :
    ⟪blockCenter q N i k,blockCenter r N j l⟫_ℂ = 0 :=
  block_separate (center_mem q N i k) (center_mem r N j l) (center_mean q N i k) (domain_disjoint hij N)

lemma center_sq (hh : qᴴ = q) (N i k : ℕ) :
    ‖blockCenter q N i k‖^2 ≤ (blockMoment q N (k+k)).re := by
  have h := center_mean q N i k
  have hu : ⟪blockMoment q N k • Setting.one,blockCenter q N i k⟫_ℂ = 0 := by
    rw [inner_smul_left,h,mul_zero]
  have he := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ hu
  have he' : blockMoment q N k • Setting.one + blockCenter q N i k = blockPower q N i k := by
    rw [blockCenter,add_comm,sub_add_cancel]
  simp only [he',← sq] at he
  rw [← block_pair hh N i k k,← RCLike.re_to_complex,← @norm_sq_eq_re_inner ℂ,he]
  exact le_add_of_nonneg_left (sq_nonneg _)

end Kpz.ModeExclusion.Microscopic
