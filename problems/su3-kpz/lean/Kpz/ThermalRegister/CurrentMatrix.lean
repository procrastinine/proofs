import Kpz.ThermalRegister.CurrentAlphabet

/-!
# From entry bounds to joint operator bounds

In a fixed physical dimension, recovering the complete matrix and
its first two register commutators from their entries costs at most
the number of physical matrix entries.
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Kpz.Rows.Finite
open Kpz.ThermalVertex Kpz.ThermalCurrent.Sparse
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.ThermalRegister.Response

variable {N d n : ℕ} {G : LieAlg N} {α : Type} [Fintype α] [DecidableEq α]
    {V : Rep G (Fin d)} {i : Fin n} {M : Joint α d n} {E : Finset (Fin n)}
    {ι : Type} {L : ι → Mat α} {ε a b c : ℝ} {X Y : Mat α}

lemma entry_bound {Z : PairM α (Fin d)} (h : ∀ i j, ‖entry i j Z‖ ≤ a) :
    ‖Z‖ ≤ (d:ℝ)^2 * a := by
  conv_lhs => rw [entries Z]
  have hu (p : Fin d × Fin d) :
      ‖auxHom α (Fin d) (entry p.1 p.2 Z) * siteHom α (Fin d) (eu p.1 p.2)‖ ≤ a := by
    exact (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _)
      ((norm_siteHom _ _).trans (norm_eu_le _ _))).trans
      ((norm_register _).trans (h p.1 p.2)))
  refine (norm_sum_le_of_le _ fun p _ => hu p).trans_eq ?_
  rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,sq]

lemma entry_ad (X : Mat α) (Z : PairM α (Fin d)) (i j : Fin d) :
    entry i j (adM (auxHom α _ X) Z) = adM X (entry i j Z) := by
  ext k l
  simp only [ad_apply,entry_apply,Matrix.sub_apply,auxHom_apply,kron1_mul_apply,mul_kron1_apply]
  rfl

lemma smooth_entries {Z : PairM α (Fin d)}
    (h : ∀ i j, Smooth L ε (entry i j Z) a) :
    Smooth (fun i => auxHom α (Fin d) (L i)) ε Z ((d:ℝ)^2 * a) := by
  refine Smooth.of_bounds (entry_bound fun i j => (h i j).norm) ?_ ?_
  · intro k
    rw [mul_left_comm]
    exact entry_bound (fun i j => by rw [entry_ad]; exact (h i j).first k)
  · intro k l
    rw [mul_left_comm]
    exact entry_bound (fun i j => by
      rw [entry_ad,entry_ad,sq ε,mul_assoc]
      exact ((h i j).next l).first k)

lemma Entries.joint {Z : PairM α (Fin d)} (h : Entries L ε Z a) :
    Smooth (fun i => auxHom α (Fin d) (L i)) ε Z ((d:ℝ)^2 * a) :=
  smooth_entries fun i j => (h i j).toSmooth

end Kpz.ThermalRegister.Response

