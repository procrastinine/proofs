module

public import Squeezing.QuarticThermalSpectatorTensor
public import Squeezing.QuarticThermalDefect

@[expose] public section

/-!
# Total spin of one block

The Casimir is the maximal value minus a sum of exchange defects. This
identity makes it possible to disconnect a spectator block from the
rotational energy using only exchange interactions.
-/

noncomputable section
namespace Squeezing.QuarticThermal.Spectator

open ChainOperators Exchange HybridQuench HybridCasimir HybridCap
open scoped InnerProductSpace

variable {N a m : ℕ}

def pair (i j : Fin N) : Op N := 1 - permutation (Equiv.swap i j)

def between (f : Fin a → Fin N) (g : Fin m → Fin N) : Op N :=
  ∑ i, ∑ j, pair (f i) (g j)

def blockSpin (f : Fin m → Fin N) : Op N :=
  (cap m:ℂ) • (1 : Op N) - (1/2:ℂ) • between f f

theorem pair_comm (i j : Fin N) : pair i j = pair j i := by
  rw [pair,pair,Equiv.swap_comm]

theorem between_comm (f : Fin a → Fin N) (g : Fin m → Fin N) :
    between f g = between g f := by
  unfold between
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => pair_comm _ _

theorem between_rotational (f : Fin a → Fin N) (g : Fin m → Fin N) : Rotational (between f g) := by
  have he : between f g =
      HybridQuench.exchange (fun p : Fin a × Fin m => f p.1) (fun p => g p.2) (fun _ => 1) := by
    rw [exchange,Fintype.sum_prod_type]
    simp only [between,pair,Complex.ofReal_one,one_smul]
  rw [he]
  exact Rotational.exchange _ _ _

theorem block_rotational (f : Fin m → Fin N) : Rotational (blockSpin f) := by
  refine rotational_sub ((rotational_one N).scalar _) ?_
  simpa only [Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat] using
    (between_rotational f f).scalar (1/2)

theorem block_plus (f : Fin m → Fin N) : blockSpin f (plusX N) = (cap m:ℂ) • plusX N := by
  have hp (i j : Fin N) : pair i j (plusX N) = 0 := by
    apply sub_eq_zero.mpr
    exact PiLp.ext (fun x => (plusX_symmetric N (Equiv.swap i j) x).symm)
  simp only [blockSpin,between,sub_apply,smul_apply,one_apply_eq_self,sum_apply,hp,
    Finset.sum_const_zero,smul_zero,sub_zero]

theorem dot_identity (i j : Fin N) : dotOp i j =
    ((1 + if i=j then 2 else 0 : ℂ) • (1 : Op N)) - (2:ℂ) • pair i j := by
  apply ContinuousLinearMap.ext
  intro v
  rw [sub_apply,smul_apply,one_apply_eq_self,smul_apply,pair,sub_apply,one_apply_eq_self]
  by_cases h : i=j
  · subst j
    have hp : permutation (Equiv.swap i i) v = v := by rw [Equiv.swap_self]; rfl
    rw [pauli_same,hp,sub_self,smul_zero,sub_zero,ite_eq_left rfl]
    norm_num
  · rw [pauli_pair i j h,ite_eq_right h]
    change (2:ℂ) • permute (Equiv.swap i j) v - v =
      (1+0:ℂ) • v - (2:ℂ) • (v - permute (Equiv.swap i j) v)
    module

theorem casimir_identity (N : ℕ) : casimir N = blockSpin (id : Fin N → Fin N) := by
  rw [casimir_sum,blockSpin,between]
  simp only [dot_identity,Finset.sum_sub_distrib,←Finset.sum_smul,←Finset.smul_sum,id_eq,
    smul_sub,smul_smul]
  have hs : (∑ i : Fin N, ∑ j : Fin N, (1 + if i=j then 2 else 0 : ℂ)) =
      (N:ℂ)*(N+2) := by
    simp [Finset.sum_add_distrib,mul_add]
  rw [hs]
  unfold cap
  push_cast
  module

theorem block_right (u : Space a) (v : Space m) :
    blockSpin (Fin.natAdd a : Fin m → Fin (a+m)) (tensor u v) =
      tensor u (casimir m v) := by
  have hp (i j : Fin m) :
      pair (Fin.natAdd a i) (Fin.natAdd a j) (tensor u v) = onRight u (pair i j v) := by
    rw [pair,pair,sub_apply,sub_apply,one_apply_eq_self,one_apply_eq_self,
      map_sub,swap_right]
    rfl
  rw [casimir_identity]
  change _ = onRight u (blockSpin id v)
  simp only [blockSpin,between,sub_apply,smul_apply,one_apply_eq_self,sum_apply,
    id_eq,map_sub,map_smul,map_sum,hp]
  rfl

theorem block_left (u : Space a) (v : Space m) :
    blockSpin (Fin.castAdd m : Fin a → Fin (a+m)) (tensor u v) =
      tensor (casimir a u) v := by
  have hp (i j : Fin a) :
      pair (Fin.castAdd m i) (Fin.castAdd m j) (tensor u v) = onLeft v (pair i j u) := by
    rw [pair,pair,sub_apply,sub_apply,one_apply_eq_self,one_apply_eq_self,
      map_sub,swap_left]
    rfl
  rw [casimir_identity]
  change _ = onLeft v (blockSpin id u)
  simp only [blockSpin,between,sub_apply,smul_apply,one_apply_eq_self,sum_apply,
    id_eq,map_sub,map_smul,map_sum,hp]
  rfl

end Squeezing.QuarticThermal.Spectator
