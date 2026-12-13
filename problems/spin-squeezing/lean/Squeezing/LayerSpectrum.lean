module

public import Squeezing.LayerHamiltonian

@[expose] public section

/-!
# A common eigenbasis of the layer Hamiltonians

For each simultaneous eigenvector of the interaction and the measured
charge, append a computational-basis vector on the hidden spins. This
gives a joint eigenbasis with the same hidden diagonal contribution
in the two energies.
-/

noncomputable section
namespace Squeezing.Layer

open ChainOperators Exchange QuarticThermal.Spectator
open scoped InnerProductSpace

variable {N M : ℕ} {ι : Type*} [Fintype ι]

theorem jointBasis_exists (B : OrthonormalBasis ι ℂ (Space N)) (M : ℕ) :
    ∃ T : OrthonormalBasis (ι × Config M) ℂ (Space (N+M)),
      ∀ i, T i = tensor (B i.1) (EuclideanSpace.single i.2 1) := by
  let t (i : ι × Config M) := tensor (B i.1) (EuclideanSpace.single i.2 1)
  have ho : Orthonormal ℂ t := by
    classical
    rw [orthonormal_iff_ite]
    rintro ⟨i,j⟩ ⟨k,l⟩
    dsimp only [t]
    rw [tensor_inner,orthonormal_iff_ite.mp B.orthonormal,EuclideanSpace.inner_single_left]
    by_cases hik : i=k <;> by_cases hjl : j=l <;> simp [hik,hjl,Ne.symm]
  have hι : Fintype.card ι = 2^N := by
    rw [←Module.finrank_eq_card_basis B.toBasis]
    simp [Space,finrank_euclideanSpace,Config]
  have hd : Fintype.card (ι × Config M) = Module.finrank ℂ (Space (N+M)) := by
    simp [hι,Space,finrank_euclideanSpace,Config,pow_add]
  refine ⟨OrthonormalBasis.mk ho (ho.linearIndependent.span_eq_top_of_card_eq_finrank' hd).ge,?_⟩
  intro i
  rw [OrthonormalBasis.coe_mk]

def jointBasis (B : OrthonormalBasis ι ℂ (Space N)) (M : ℕ) :
    OrthonormalBasis (ι × Config M) ℂ (Space (N+M)) := (jointBasis_exists B M).choose

theorem jointBasis_apply (B : OrthonormalBasis ι ℂ (Space N)) (M : ℕ) (i : ι × Config M) :
    jointBasis B M i = tensor (B i.1) (EuclideanSpace.single i.2 1) :=
  (jointBasis_exists B M).choose_spec i

theorem tensor_smul (u : Space N) (v : Space M) (c : ℂ) :
    tensor (c • u) v = c • tensor u v := (onLeft v).map_smul c u

theorem good_eigen {K : Op N} {u : Space N} {E m : ℝ}
    (hK : K u = (E:ℂ) • u) (hQ : jz N u = (m:ℂ) • u) (a b : ℝ)
    (V : Config M → ℝ) (y : Config M) :
    (good K M a b + hidden (N:=N) V : Op (N+M)) (tensor u (EuclideanSpace.single y 1)) =
      ((E + (a*m^2 + (6*b-a)*charge y^2)/(2*N) + V y:ℝ):ℂ) •
        tensor u (EuclideanSpace.single y 1) := by
  rw [good_eq,block_tensor,goodBlock,sector_eigen hK hQ,tensor_smul]
  congr 2
  ring

theorem bad_eigen {K : Op N} {u : Space N} {E m : ℝ}
    (hK : K u = (E:ℂ) • u) (hQ : jz N u = (m:ℂ) • u) (b : ℝ)
    (V : Config M → ℝ) (y : Config M) :
    (bad K M b + hidden (N:=N) V : Op (N+M)) (tensor u (EuclideanSpace.single y 1)) =
      ((E + b/(2*N)*(m^2+(m+2*charge y)^2) + V y:ℝ):ℂ) •
        tensor u (EuclideanSpace.single y 1) := by
  rw [bad_eq,block_tensor,badBlock,sector_eigen hK hQ,tensor_smul]
  congr 2
  simp only [charge,div_eq_mul_inv,mul_inv]
  ring

theorem Q_eigen (M : ℕ) {u : Space N} {m : ℝ} (hQ : jz N u = (m:ℂ) • u)
    (y : Config M) :
    Q N M (tensor u (EuclideanSpace.single y 1)) =
      (m:ℂ) • tensor u (EuclideanSpace.single y 1) := by
  rw [Q,measured,block_tensor,hQ,tensor_smul]

theorem L_eigen (u : Space N) (y : Config M) :
    L N M (tensor u (EuclideanSpace.single y 1)) =
      (charge y:ℂ) • tensor u (EuclideanSpace.single y 1) := by
  rw [L,hidden,block_tensor,smul_apply,one_apply_eq_self,tensor_smul]

end Squeezing.Layer
