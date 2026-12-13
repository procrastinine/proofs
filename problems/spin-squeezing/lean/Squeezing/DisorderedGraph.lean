module

public import Squeezing.DisorderedBond
public import Squeezing.QuarticThermalPauli

@[expose] public section

/-!
# A fixed array of signed exchange dimers

In each four-site cell there is a ferromagnetic dimer with coefficient
eight and an antiferromagnetic dimer with coefficient minus one. The
rotation-invariant Hamiltonian is the sum of the cell energies. Every
site belongs to one exchange bond.
-/

noncomputable section
namespace Squeezing.Disordered

open ChainOperators Exchange HybridQuench HybridCasimir HybridGibbs Conjecture
open QuarticThermal QuarticThermal.Spectator
open scoped InnerProductSpace

variable {N a m n : ℕ}

def cell (f : Fin 4 → Fin N) : Op N :=
  ((8:ℝ):ℂ) • pair (f 0) (f 1) + ((-1:ℝ):ℂ) • pair (f 2) (f 3)

def sites (i : Fin n) (j : Fin 4) : Fin (4*n) := ⟨4*i.val + j.val,by omega⟩

def background (n : ℕ) : Op (4*n) := ∑ i : Fin n, cell (sites i)

def cellZ (β : ℝ) := bondZ 8 β * bondZ (-1) β

theorem cell_rotational (f : Fin 4 → Fin N) : Rotational (cell f) :=
  ((pair_rotational _ _).scalar _).add ((pair_rotational _ _).scalar _)

theorem background_rotational (n : ℕ) : Rotational (background n) := by
  have ht (s : Finset (Fin n)) : Rotational (∑ i ∈ s, cell (sites i)) := by
    induction s using Finset.induction with
    | empty =>
      rw [Finset.sum_empty]
      have h := (rotational_one (4*n)).scalar 0
      simpa only [Complex.ofReal_zero,zero_smul ℂ (1 : Op (4*n))] using h
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi]
      exact (cell_rotational _).add ih
  exact ht _

theorem background_order (n : ℕ) : Order 2 (background n) :=
  Order.sum _ (fun _ => ((Order.swap _ _).scalar _).add ((Order.swap _ _).scalar _))

theorem background_plus (n : ℕ) : background n (plusX (4*n)) = 0 := by
  have hp (i j : Fin (4*n)) : pair i j (plusX (4*n)) = 0 := by
    apply sub_eq_zero.mpr
    exact PiLp.ext (fun x => (plusX_symmetric _ (Equiv.swap i j) x).symm)
  simp only [background,cell,sum_apply,add_apply,smul_apply,hp,smul_zero,
    add_zero,Finset.sum_const_zero]

private theorem left_pair (u : Space a) (v : Space m) (i j : Fin a) :
    pair (Fin.castAdd m i) (Fin.castAdd m j) (tensor u v) = onLeft v (pair i j u) := by
  rw [pair,pair,sub_apply,sub_apply,one_apply_eq_self,one_apply_eq_self,map_sub,swap_left]
  rfl

private theorem right_pair (u : Space a) (v : Space m) (i j : Fin m) :
    pair (Fin.natAdd a i) (Fin.natAdd a j) (tensor u v) = onRight u (pair i j v) := by
  rw [pair,pair,sub_apply,sub_apply,one_apply_eq_self,one_apply_eq_self,map_sub,swap_right]
  rfl

theorem cell_statistics : Statistics (cell id) cellZ := by
  apply (bond_statistics 8).join (bond_statistics (-1))
  intro u v
  change (((8:ℝ):ℂ) • pair (Fin.castAdd 2 (0 : Fin 2)) (Fin.castAdd 2 (1 : Fin 2)) +
    ((-1:ℝ):ℂ) • pair (Fin.natAdd 2 (0 : Fin 2)) (Fin.natAdd 2 (1 : Fin 2))) (tensor u v) =
    onLeft v (bond 8 u) + onRight u (bond (-1) v)
  rw [add_apply,smul_apply,smul_apply,left_pair,right_pair,bond,bond,smul_apply,smul_apply,
    map_smul,map_smul]

theorem extend (n : ℕ) (u : Space (4*n)) (v : Space 4) :
    background (n+1) (tensor u v) =
      tensor (background n u) v + tensor u (cell id v) := by
  have h₀ (i : Fin n) (j : Fin 4) :
      sites i.castSucc j = Fin.castAdd 4 (sites i j) := rfl
  have h₁ (j : Fin 4) : sites (Fin.last n) j = Fin.natAdd (4*n) j := rfl
  change _ = onLeft v (background n u) + onRight u (cell id v)
  rw [background,Fin.sum_univ_castSucc,add_apply]
  congr 1
  · simp only [background,sum_apply,cell,add_apply,smul_apply,h₀,map_sum,
      map_add,map_smul]
    apply Finset.sum_congr rfl
    intro i _
    rw [left_pair u v,left_pair u v]
  · simp only [cell,add_apply,smul_apply,h₁,id_eq,map_add,map_smul]
    rw [right_pair u v,right_pair u v]

theorem statistics (n : ℕ) : Statistics (background n) (fun β => cellZ β ^ n) := by
  induction n with
  | zero =>
    obtain ⟨t⟩ := levels (background_rotational 0) (background_rotational 0) (Commute.refl _)
    refine ⟨t.B,fun _ => 0,fun _ => 0,?_,?_,?_⟩
    · intro i
      simp [background]
    · intro i
      have hm : t.m i = 0 := abs_nonpos_iff.mp (by simpa using t.charge_cap i)
      rw [t.hm,hm]
    · intro β
      simp [weights]
  | succ n ih =>
    simp_rw [pow_succ]
    exact ih.join cell_statistics (extend n)

end Squeezing.Disordered
