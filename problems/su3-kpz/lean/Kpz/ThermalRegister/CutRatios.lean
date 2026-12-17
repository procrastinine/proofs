import Kpz.ThermalRegister.CutHalfEnergy
import Kpz.ThermalRegister.CutMetric

/-!
# Comparing Gibbs norms by relative weights

To compare several consecutive changes of the Hamiltonian, both
directions of the comparison can be retained with a single bound.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Kpz.Rows.Finite
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder

namespace Kpz.ThermalTransport

variable {d n k l s : ℕ} {α γ δ : Type} [Fintype α] [DecidableEq α]
    [Fintype γ] [DecidableEq γ] [Fintype δ] [DecidableEq δ]
    {R : Gate α d} {S : Gate γ d}

namespace Auxiliary

variable {ι : Type} [Fintype ι] [DecidableEq ι]

structure RatioBound (H K : Matrix ι ι ℂ) (β c : ℝ) : Prop where
  forward : ‖relative H K β‖ ≤ c
  backward : ‖relative K H β‖ ≤ c

namespace RatioBound

variable {H K L U : Matrix ι ι ℂ} {β a c : ℝ}

lemma symm (h : RatioBound H K β a) : RatioBound K H β a :=
  ⟨h.backward,h.forward⟩

lemma telescope (H K L : Matrix ι ι ℂ) (β : ℝ) :
    relative H L β = relative H K β * relative K L β := by
  rw [relative,relative,relative,Matrix.mul_assoc,← Matrix.mul_assoc (weight K _),
    weight_mul_neg,Matrix.one_mul]

lemma trans (h : RatioBound H K β a) (h' : RatioBound K L β c) : RatioBound H L β (a*c) := by
  have ha := (norm_nonneg _).trans h.forward
  have hc := (norm_nonneg _).trans h'.forward
  constructor
  · rw [telescope H K L]
    exact (norm_mul_le _ _).trans (mul_le_mul h.forward h'.forward (norm_nonneg _) ha)
  · rw [telescope L K H,mul_comm a]
    exact (norm_mul_le _ _).trans (mul_le_mul h'.backward h.backward (norm_nonneg _) hc)

lemma map (h : RatioBound H K β a) (f : Matrix ι ι ℂ →⋆ₐ[ℂ] Matrix γ γ ℂ) :
    RatioBound (f H) (f K) β a := by
  have he (X Y : Matrix ι ι ℂ) :
      relative (f X) (f Y) β = f (relative X Y β) := by
    change relative (f.toAlgHom X) (f.toAlgHom Y) β = _
    rw [relative,weight_hom,weight_hom,← map_mul]
    rfl
  constructor
  · rw [he]; exact (NonUnitalStarAlgHom.norm_apply_le f _).trans h.forward
  · rw [he]; exact (NonUnitalStarAlgHom.norm_apply_le f _).trans h.backward

lemma undo (h : RatioBound (turnBy U H) (turnBy U K) β a) (hu : Uᴴ * U = 1) :
    RatioBound H K β a := by
  have hv : Uᴴᴴ * Uᴴ = 1 := by rw [conjTranspose_conjTranspose,mul_eq_one_comm.mp hu]
  have hh : RatioBound (turnBy Uᴴ (turnBy U H)) (turnBy Uᴴ (turnBy U K)) β a :=
    h.map (turnHom _ hv)
  rwa [turnBy_remove hu,turnBy_remove hu] at hh

lemma compare [Nonempty ι] (h : RatioBound H K β c) (hh : RatioBound H K (β/2) a)
    (hH : Hᴴ = H) (hK : Kᴴ = K) (A : Matrix ι ι ℂ) :
    thermalNorm K β A ≤ a * Real.sqrt c * thermalNorm H β A := by
  have ha := (norm_nonneg _).trans hh.forward
  have hc := (norm_nonneg _).trans h.forward
  have hn := thermalNorm_nonneg H β A
  apply (sq_le_sq₀ (thermalNorm_nonneg _ _ _) (by positivity)).mp
  rw [mul_pow,mul_pow,Real.sq_sqrt hc,thermalNorm_sq _ _ _ hK,thermalNorm_sq _ _ _ hH]
  exact (second_moment H K β A hH hK).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hh.forward 2)
      h.backward (norm_nonneg _) (sq_nonneg _)) (gibbs_nonneg _ _ _ hH))

end RatioBound

variable [NeZero d] (η : Bond d) (β : ℝ) [Nonempty α]

lemma Perturbation.ratioBound {i : Fin (n+1)} {X : Joint α d (n+1)} {B : ℝ}
    (h : Perturbation i X B) :
    RatioBound (free η α n) (free η α n + X) β (2 * price η (-β) B) :=
  ⟨h.relative_norm η β,h.relative_inv η β⟩

lemma Perturbation.halfBound {b : Bool} {i : Fin (halfEdges b n+1)}
    {X : Joint α d (halfEdges b n+1)} {B : ℝ} (h : Perturbation i X B) :
    RatioBound (splitFree η α n) (splitFree η α n + padHalf b n X) β (2 * price η (-β) B) := by
  have hx := padHalf_other η b n (free η α _)
  have hy := padHalf_other η b n X
  have hm := (h.ratioBound η β).map (padHalf b n)
  rw [map_add] at hm
  constructor
  · rw [splitFree_eq η b,relative_joint_split hx hy]
    exact hm.forward
  · rw [splitFree_eq η b,add_right_comm _ _ (padHalf b n X),
      show padHalf b n (free η α _) + padHalf (!b) n (free η α _) =
        (padHalf b n (free η α _) + padHalf b n X) + padHalf (!b) n (free η α _) + -padHalf b n X
          from by abel,relative_joint_split (hx.add_left hy) hy.neg_left,add_neg_cancel_right]
    exact hm.backward


def middleBond (n : ℕ) : Fin (edges n) := ⟨n+1,by unfold edges; omega⟩

omit [Nonempty α] in
lemma splitFree_erase (n : ℕ) :
    splitFree η α n = siteHom α _ (bondEnergy η (univ.erase (middleBond n))) := by
  let L := ballBonds (endSite false (edges n)) (halfEdges false n)
  let R := ballBonds (endSite true (edges n)) (halfEdges true n)
  have hd : Disjoint L R := by
    refine Finset.disjoint_left.mpr (fun i hi hi' => ?_)
    simp [L,R,endSite,edges,halfEdges] at hi hi'
    omega
  have he : univ.erase (middleBond n) = L ∪ R := by
    ext i
    have h := i.isLt
    simp [L,R,endSite,edges,halfEdges,middleBond,Fin.ext_iff] at h ⊢
    omega
  rw [splitFree,padHalf_patch,padHalf_patch,← map_add,he,bondEnergy,sum_union hd]
  rfl

omit [Nonempty α] in
lemma splitFree_herm (n : ℕ) : (splitFree η α n)ᴴ = splitFree η α n := by
  rw [splitFree_erase,conjTranspose_siteHom,bondEnergy_herm]

omit [Nonempty α] in
lemma free_split_ratioBound (n : ℕ) :
    RatioBound (free η α (edges n)) (splitFree η α n) β (correctionBound η (-β)) := by
  let j := middleBond n
  have hm : RatioBound (bondEnergy η (univ : Finset (Fin (edges n))))
      (bondEnergy η (univ.erase j)) β (correctionBound η (-β)) := by
    have he : ∀ i : Fin (edges n), i ≠ j → (i ∈ univ ↔ i ∈ univ.erase j) :=
      fun i hi => by simp [hi]
    have hp := correction_norm η j univ (univ.erase j) (-β) he
    have hq := correction_norm η j (univ.erase j) univ (-β) (fun i hi => (he i hi).symm)
    rw [correction,neg_neg] at hp hq
    exact ⟨hp,hq⟩
  rw [free,HZ_bonds,splitFree_erase]
  exact hm.map (ThermalCurrent.Laurent.siteStar _ _)

end Auxiliary
end Kpz.ThermalTransport
