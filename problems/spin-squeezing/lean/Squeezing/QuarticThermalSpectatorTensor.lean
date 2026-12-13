module

public import Squeezing.QuarticThermalSpectatorTrace

@[expose] public section

/-!
# Separating two groups of spins

The two blocks are represented within the original qubit Hilbert space
by concatenating configurations. Swaps inside a block act on a single
factor of every product vector.
-/

noncomputable section
namespace Squeezing.QuarticThermal.Spectator

open ChainOperators Exchange HybridQuench
open scoped InnerProductSpace

variable {a m : ℕ}

def tensor (u : Space a) (v : Space m) : Space (a+m) :=
  WithLp.toLp 2 (fun z => u (fun i => z (Fin.castAdd m i)) * v (fun i => z (Fin.natAdd a i)))

theorem tensor_append (u : Space a) (v : Space m) (x : Config a) (y : Config m) :
    tensor u v (Fin.append x y) = u x * v y := by
  simp [tensor, Fin.append_left, Fin.append_right]

def onLeft (v : Space m) : Space a →ₗ[ℂ] Space (a+m) where
  toFun u := tensor u v
  map_add' u w := by
    apply PiLp.ext
    intro x
    simp [tensor,add_mul]
  map_smul' c u := by
    apply PiLp.ext
    intro x
    simp [tensor,mul_assoc]

def onRight (u : Space a) : Space m →ₗ[ℂ] Space (a+m) where
  toFun v := tensor u v
  map_add' v w := by
    apply PiLp.ext
    intro x
    simp [tensor,mul_add]
  map_smul' c v := by
    apply PiLp.ext
    intro x
    simp [tensor,mul_left_comm]

theorem tensor_inner (u w : Space a) (v z : Space m) :
    ⟪tensor u v,tensor w z⟫_ℂ = ⟪u,w⟫_ℂ * ⟪v,z⟫_ℂ := by
  rw [PiLp.inner_apply,PiLp.inner_apply,PiLp.inner_apply,
    ←Equiv.sum_comp (Fin.appendEquiv a m),Fintype.sum_prod_type,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  change tensor w z (Fin.append x y) * star (tensor u v (Fin.append x y)) =
    (w x * star (u x)) * (z y * star (v y))
  rw [tensor_append,tensor_append,star_mul]
  ring

theorem tensor_basis (A : OrthonormalBasis (Fin (2^a)) ℂ (Space a))
    (B : OrthonormalBasis (Fin (2^m)) ℂ (Space m)) :
    ∃ T : OrthonormalBasis (Fin (2^a) × Fin (2^m)) ℂ (Space (a+m)),
      ∀ i, T i = tensor (A i.1) (B i.2) := by
  let t (i : Fin (2^a) × Fin (2^m)) := tensor (A i.1) (B i.2)
  have ho : Orthonormal ℂ t := by
    rw [orthonormal_iff_ite]
    rintro ⟨i,j⟩ ⟨k,l⟩
    dsimp [t]
    rw [tensor_inner,orthonormal_iff_ite.mp A.orthonormal,orthonormal_iff_ite.mp B.orthonormal]
    by_cases hik : i = k <;> by_cases hjl : j = l <;> simp [hik,hjl]
  have hd : Fintype.card (Fin (2^a) × Fin (2^m)) = Module.finrank ℂ (Space (a+m)) := by
    simp [Space, finrank_euclideanSpace, Config, pow_add]
  refine ⟨OrthonormalBasis.mk ho (ho.linearIndependent.span_eq_top_of_card_eq_finrank' hd).ge,?_⟩
  intro i
  rw [OrthonormalBasis.coe_mk]

theorem swap_left (u : Space a) (v : Space m) (i j : Fin a) :
    permutation (Equiv.swap (Fin.castAdd m i) (Fin.castAdd m j)) (tensor u v) =
      tensor (permutation (Equiv.swap i j) u) v := by
  let p := Equiv.swap (Fin.castAdd m i) (Fin.castAdd m j)
  have hl (k : Fin a) : p (Fin.castAdd m k) = Fin.castAdd m (Equiv.swap i j k) := by
    by_cases h : k = i
    · subst k; simp [p]
    by_cases h' : k = j
    · subst k; simp [p]
    simp [p,Equiv.swap_apply_def,h,h']
  have hr (k : Fin m) : p (Fin.natAdd a k) = Fin.natAdd a k := by
    apply Equiv.swap_apply_of_ne_of_ne <;> intro h <;> have he := congrArg Fin.val h <;>
      simp at he <;> omega
  apply PiLp.ext
  intro x
  change u (fun k => x (p (Fin.castAdd m k))) * v (fun k => x (p (Fin.natAdd a k))) = _
  simp_rw [hl,hr]
  rfl

theorem swap_right (u : Space a) (v : Space m) (i j : Fin m) :
    permutation (Equiv.swap (Fin.natAdd a i) (Fin.natAdd a j)) (tensor u v) =
      tensor u (permutation (Equiv.swap i j) v) := by
  let p := Equiv.swap (Fin.natAdd a i) (Fin.natAdd a j)
  have hr (k : Fin m) : p (Fin.natAdd a k) = Fin.natAdd a (Equiv.swap i j k) := by
    by_cases h : k = i
    · subst k; simp [p]
    by_cases h' : k = j
    · subst k; simp [p]
    simp [p,Equiv.swap_apply_def,h,h']
  have hl (k : Fin a) : p (Fin.castAdd m k) = Fin.castAdd m k := by
    apply Equiv.swap_apply_of_ne_of_ne <;> intro h <;> have he := congrArg Fin.val h <;>
      simp at he <;> omega
  apply PiLp.ext
  intro x
  change u (fun k => x (p (Fin.castAdd m k))) * v (fun k => x (p (Fin.natAdd a k))) = _
  simp_rw [hl,hr]
  rfl

end Squeezing.QuarticThermal.Spectator
