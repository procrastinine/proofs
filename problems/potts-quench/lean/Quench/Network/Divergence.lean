module

public import Quench.Network.Rings

/-!
# Residue fluxes on edges and their sources
-/

@[expose] public section
noncomputable section

open Finset

namespace Quench.FK.Network.Fourier

open scoped Classical
open Potts Matrix Filter Topology

variable {J E : Type*} {Q : ℕ} [NeZero Q] [Fintype J] [DecidableEq J]
local notation "R" => ZMod Q
local notation "X" => J → R


variable [Fintype E] [DecidableEq E] (P : Network J E)
local notation "Y" => E → R

/-- The divergence uses the orientation supplied with each bond. -/
def divergence (b : Y) : X := ∑ e, move (P.ends e) (b e)

omit [NeZero Q] [DecidableEq E] in
theorem divergence_total (b : Y) : total (divergence P b) = 0 := by
  simp only [total,divergence,Finset.sum_apply]
  rw [sum_comm]
  exact sum_eq_zero fun e _ => move_total _ _

omit [NeZero Q] [Fintype J] [DecidableEq E] in
theorem divergence_add (b d : Y) :
    divergence P (b+d) = divergence P b + divergence P d := by
  simp only [divergence,move,Pi.add_apply,Pi.single_add,← sum_add_distrib]
  exact sum_congr rfl fun i _ => by abel

omit [NeZero Q] [Fintype J] in
theorem divergence_single (e : E) (a : R) :
    divergence P (Pi.single e a) = move (P.ends e) a := by
  unfold divergence
  rw [sum_eq_single e]
  · rw [Pi.single_eq_same]
  · exact fun i _ hi => by simp [Pi.single_eq_of_ne hi,move]
  · simp

/-- Edge configurations map to the block of charge equal to the total source. -/
def source (k : X) (b : Y) : Sector J (total k) :=
  ⟨k + divergence P b,by rw [total_add,divergence_total,add_zero]⟩

omit [NeZero Q] in
theorem source_move (k : X) (b : Y) (e : E) (a : R) :
    (source P k (b+Pi.single e a)).val =
      (source P k b).val + move (P.ends e) a := by
  simp only [source,divergence_add,divergence_single,add_assoc]

/-- An edge spin is free to change. Each vertex rewards one prescribed
value of its divergence. -/
def edgeGenerator (k : X) : Matrix (Y) (Y) ℝ := fun b d =>
  δ b d * fieldWeight P (k + divergence P b) +
    ∑ e, P.exchange e * recolour e b d

def edgeHamiltonian (k : X) := P.shift • (1 : Matrix (Y) (Y) ℝ) - edgeGenerator P k

theorem edge_nonneg (k : X) (b d : Y) : 0 ≤ edgeGenerator P k b d :=
  add_nonneg (mul_nonneg (δ_nonneg _ _) (sum_nonneg fun _ _ =>
    mul_nonneg (P.field_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (δ_nonneg _ _))))
    (sum_nonneg fun _ _ => mul_nonneg (P.exchange_nonneg _)
      (prod_nonneg fun _ _ => δ_nonneg _ _))

theorem edge_symm (k : X) : (edgeGenerator P k)ᵀ = edgeGenerator P k := by
  ext b d
  rw [transpose_apply]
  by_cases h : b = d
  · rw [h]
  simp only [edgeGenerator,δ,h,Ne.symm h,ite_false,zero_mul,zero_add]
  refine sum_congr rfl fun e _ => congrArg (P.exchange e * ·) ?_
  exact prod_congr rfl fun j _ => by simp only [δ,eq_comm]


private theorem sector_eval {s : R} (v : Sector J s → ℝ) (a : Sector J s) :
    ∑ l : Sector J s, δ a.val l.val * v l = v a := by
  simp only [δ,Subtype.val_inj,ite_mul,one_mul,zero_mul,sum_ite_eq,mem_univ,ite_true]

theorem edge_action (k : X) (v : Sector J (total k) → ℝ) (b : Y) :
    (edgeGenerator P k *ᵥ (v ∘ source P k)) b =
      (block P (total k) *ᵥ v) (source P k b) := by
  let x := source P k b
  have ha : ∑ l : Sector J (total k), δ x.val l.val *
      fieldWeight P l.val * v l = fieldWeight P x.val * v x := by
    simpa only [mul_assoc] using sector_eval (fun l => fieldWeight P l.val * v l) x
  have hb : ∑ d, δ b d * fieldWeight P (k + divergence P b) *
      (v ∘ source P k) d = fieldWeight P x.val * v x := by
    simp [δ,x,source]
  simp only [mulVec,dotProduct,edgeGenerator,block,submatrix_apply,dual,
    add_mul,Finset.sum_mul,sum_add_distrib]
  rw [ha,hb,add_right_inj,sum_comm,sum_comm (s := (univ : Finset (Sector J (total k))))]
  refine sum_congr rfl fun e _ => ?_
  simp only [mul_assoc,← mul_sum]
  refine congrArg (P.exchange e * ·) ?_
  have he : ∑ l : Sector J (total k), hop (P.ends e) (source P k b).val l.val * v l =
        ∑ l : Sector J (total k), hop (P.ends e) l.val (source P k b).val * v l :=
    sum_congr rfl fun l _ => congrArg (· * v l) (hop_symm _ _ _)
  rw [he]
  simp only [recolour_eq,hop,Finset.sum_mul]
  rw [sum_comm,sum_comm (s := (univ : Finset (Sector J (total k))))]
  refine sum_congr rfl fun c _ => ?_
  rw [← source_move]
  rw [sector_eval]
  simp [δ]
end Quench.FK.Network.Fourier
end
