module

public import Squeezing.QuarticThermalSpectatorSpin

@[expose] public section

/-!
# A graph with an exactly free spectator block

Add exchange coefficients cancelling the cross-block and spectator
parts of the full Casimir. The remaining isotropic energy acts entirely
on the active block, although the axial charge and measured spin still
include every site.
-/

noncomputable section
namespace Squeezing.QuarticThermal.Spectator

open ChainOperators HybridQuench HybridCasimir
open scoped InnerProductSpace

variable {a m : ℕ} {Edge : Type*} [Fintype Edge]

abbrev Edges (a m : ℕ) (Edge : Type*) :=
  Edge ⊕ ((Fin a × Fin m) ⊕ (Fin m × Fin m))

def left (m : ℕ) (l : Edge → Fin a) : Edges a m Edge → Fin (a+m)
  | .inl e => Fin.castAdd m (l e)
  | .inr (.inl ij) => Fin.castAdd m ij.1
  | .inr (.inr ij) => Fin.natAdd a ij.1

def right (m : ℕ) (r : Edge → Fin a) : Edges a m Edge → Fin (a+m)
  | .inl e => Fin.castAdd m (r e)
  | .inr (.inl ij) => Fin.natAdd a ij.2
  | .inr (.inr ij) => Fin.natAdd a ij.2

def weight (a m : ℕ) (J : Edge → ℝ) : Edges a m Edge → ℝ
  | .inl e => J e
  | .inr (.inl _) => -1/((a+m:ℕ):ℝ)
  | .inr (.inr _) => -1/(2*((a+m:ℕ):ℝ))

def full (m : ℕ) (l r : Edge → Fin a) (J : Edge → ℝ) :=
  base (left m l) (right m r) (weight a m J)

def active (m : ℕ) (l r : Edge → Fin a) (J : Edge → ℝ) : Op a :=
  HybridQuench.exchange l r J + ((-1/((a+m:ℕ):ℝ):ℝ):ℂ) •
    ((cap (a+m):ℂ) • (1 : Op a) - (1/2:ℂ) • between id id)

theorem active_rotational (m : ℕ) (l r : Edge → Fin a) (J : Edge → ℝ) :
    Rotational (active m l r J) := by
  apply (Rotational.exchange l r J).add
  apply Rotational.scalar
  refine rotational_sub ((rotational_one a).scalar _) ?_
  simpa only [Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat] using
    (between_rotational (id : Fin a → Fin a) id).scalar (1/2)

theorem all_pairs (a m : ℕ) :
    between (id : Fin (a+m) → Fin (a+m)) id =
      between (Fin.castAdd m : Fin a → Fin (a+m)) (Fin.castAdd m) +
      between (Fin.castAdd m : Fin a → Fin (a+m)) (Fin.natAdd a) +
      (between (Fin.castAdd m : Fin a → Fin (a+m)) (Fin.natAdd a) +
      between (Fin.natAdd a : Fin m → Fin (a+m)) (Fin.natAdd a)) := by
  rw [between,Fin.sum_univ_add]
  have h (i : Fin (a+m)) : (∑ j : Fin (a+m), pair i j) =
      (∑ j : Fin a, pair i (Fin.castAdd m j)) +
        ∑ j : Fin m, pair i (Fin.natAdd a j) :=
    Fin.sum_univ_add (pair i)
  simp only [id_eq,h,Finset.sum_add_distrib]
  unfold between
  congr 2
  exact between_comm _ _

theorem exchange_split (m : ℕ) (l r : Edge → Fin a) (J : Edge → ℝ) :
    HybridQuench.exchange (left m l) (right m r) (weight a m J) =
      HybridQuench.exchange (Fin.castAdd m ∘ l) (Fin.castAdd m ∘ r) J +
      (((-1/((a+m:ℕ):ℝ):ℝ):ℂ) • between (Fin.castAdd m : Fin a → Fin (a+m)) (Fin.natAdd a) +
       ((-1/(2*((a+m:ℕ):ℝ)):ℝ):ℂ) • between (Fin.natAdd a : Fin m → Fin (a+m)) (Fin.natAdd a)) := by
  rw [exchange,Fintype.sum_sum_type,Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_prod_type]
  simp only [left,right,weight,exchange,Function.comp_apply,between,pair,Finset.smul_sum]

theorem full_formula (m : ℕ) (l r : Edge → Fin a) (J : Edge → ℝ) :
    full m l r J = HybridQuench.exchange (Fin.castAdd m ∘ l) (Fin.castAdd m ∘ r) J +
      ((-1/((a+m:ℕ):ℝ):ℝ):ℂ) • ((cap (a+m):ℂ) • (1 : Op (a+m)) -
        (1/2:ℂ) • between (Fin.castAdd m : Fin a → Fin (a+m)) (Fin.castAdd m)) := by
  rw [full,base,exchange_split,casimir_identity,blockSpin,all_pairs]
  push_cast
  simp only [div_eq_mul_inv,mul_inv_rev]
  module

theorem full_tensor (m : ℕ) (l r : Edge → Fin a) (J : Edge → ℝ) (u : Space a) (v : Space m) :
    full m l r J (tensor u v) = tensor (active m l r J u) v := by
  have hp (i j : Fin a) :
      pair (Fin.castAdd m i) (Fin.castAdd m j) (tensor u v) = onLeft v (pair i j u) := by
    rw [pair,pair,sub_apply,sub_apply,one_apply_eq_self,one_apply_eq_self,
      map_sub,swap_left]
    rfl
  change _ = onLeft v (active m l r J u)
  rw [full_formula,active]
  change ((∑ e, (J e:ℂ) • pair (Fin.castAdd m (l e)) (Fin.castAdd m (r e))) + _) (tensor u v) =
    onLeft v (((∑ e, (J e:ℂ) • pair (l e) (r e)) + _) u)
  simp only [between,sub_apply,add_apply,smul_apply,one_apply_eq_self,sum_apply,
    id_eq,map_sub,map_add,map_smul,map_sum,hp]
  rfl

end Squeezing.QuarticThermal.Spectator
