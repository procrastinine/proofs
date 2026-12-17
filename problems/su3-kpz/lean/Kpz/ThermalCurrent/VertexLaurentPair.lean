import Kpz.ThermalCurrent.VertexLaurentUnused

/-!
# Tracial pairings and a single crossing
-/

noncomputable section
set_option linter.unusedSectionVars false

open Matrix Finset Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.ThermalCurrent

variable {α : Type} [Fintype α] [DecidableEq α]
    {N d s : ℕ} {G : LieAlg N} {V : Rep G (Fin d)} {h : ℝ}

open Kpz.Profile Kpz.ThermalRegister

namespace Laurent

variable {β γ δ : Type} [Fintype β] [DecidableEq β]
    [Fintype γ] [DecidableEq γ] [Fintype δ] [DecidableEq δ]
    {t k : ℕ}

open Kpz.Yangian.Mixed
open PowerSeries (coeff)

open ShortRoot

open Kpz.Lax Kpz.Profile.Cut Kpz.Rows.Finite

variable {m n : ℕ}

open Kpz.ThermalTransport.Auxiliary

variable {T : Ladder V h} {Q : RationalSquare V} {u : ℝ}
    {A B D : List (Slot T α)} {i j r : Slot T α}

variable [NeZero d]


def paired (X Y : Mat α) := ntr (Xᴴ * Y)

lemma paired_self (X : Mat α) : (paired X X).re = normalizedHS X ^ 2 :=
  (normalizedHS_sq X).symm

lemma paired_flip (X Y : Mat α) : (paired X Y).re = (paired Y X).re := by
  rw [paired,paired,←Complex.conj_re (ntr (Xᴴ*Y)),←Complex.star_def,
    ←ntr_conjTranspose,conjTranspose_mul,
    conjTranspose_conjTranspose]

lemma paired_norm (X Y : Mat α) : ‖paired X Y‖ ≤ normalizedHS X * normalizedHS Y := by
  have hh : normalizedHS Xᴴ = normalizedHS X := by
    apply (sq_eq_sq₀ (normalizedHS_nonneg _) (normalizedHS_nonneg _)).mp
    rw [normalizedHS_sq,normalizedHS_sq,conjTranspose_conjTranspose]
    exact congrArg Complex.re (ntr_mul_comm _ _)
  exact (norm_tauA_mul_le Xᴴ Y).trans (by rw [hh])

lemma paired_map [Nonempty β] (f : Emb α β) (X Y : Mat α) :
    paired (f X) (f Y) = paired X Y := by
  rw [paired,←star_adj,← map_mul]
  exact ntr_hom f.toAlgHom _

lemma paired_turn (U X Y : Mat α) :
    paired (turnBy Uᴴ X) Y = paired X (turnBy U Y) := by
  rw [paired,paired,turnBy,turnBy,conjTranspose_mul,conjTranspose_mul,
    conjTranspose_conjTranspose,conjTranspose_conjTranspose]
  simp only [mul_assoc]
  rw [ntr_mul_comm Uᴴ]
  simp only [mul_assoc]

lemma paired_move (U X Y : Mat α) :
    paired X (turnBy U Y) = paired (turnBy Uᴴ X) Y :=
  (paired_turn U X Y).symm

lemma paired_same {U : Mat α} (hU : IsUnitary U) (X Y : Mat α) :
    paired (turnBy Uᴴ X) (turnBy Uᴴ Y) = paired X Y := by
  rw [paired_turn,turnBy_restore hU.right]

lemma paired_middle [Nonempty α] [Nonempty β] (X : PairM α γ) (Y : PairM (α × β) γ) :
    paired (Mixed.left α β γ X) Y = paired X (eraseMiddle Y) := by
  rw [paired,paired,left_adj,←middle_left,middle_trace]

namespace Network

variable (W : Network T)

lemma paired_walk [Nonempty α] (A : List (Slot T α)) (t : ℕ) (X Y : PairM α (Cfg d m)) :
    paired (raise T t X) (turnBy (W.walk m t A) (raise T t Y)) =
      paired X (W.read m t A Y) := by
  rw [read_eq,paired_middle]

lemma bridge_commute (hi : i.Away A) (hb : i.Away B) : i.Orthogonal (W.bridge A B) := by
  intro X
  refine Commute.list_prod_right _ _ fun Y hY => ?_
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hY
  exact W.incoming_commute hi (hb j (List.mem_reverse.mp hj)) X

def whole (m : ℕ) (A B : List (Slot T α)) :=
  auxHom α (Cfg d m) (W.bridge A B) * (W.rows m B)ᴴ

lemma whole_append (hi : i.Away A) (hb : i.Away B) :
    W.whole m A (B++[i]) = (auxHom α _ (W.incoming A i) * (W.sweep m i)ᴴ) *
      W.whole m A B := by
  have hc := (W.sweep_unit m i).commute_adjoint
    (W.sweep_commute m (W.bridge_commute hi hb))
  have he : W.bridge A [i] = W.incoming A i := List.prod_singleton
  have hr : W.rows m [i] = W.sweep m i := List.prod_singleton
  rw [whole,whole,bridge_append,he,map_mul,rows_append,hr,conjTranspose_mul]
  simp only [mul_assoc]
  rw [hc.left_comm]

end Network
end Laurent
end Kpz.ThermalCurrent
