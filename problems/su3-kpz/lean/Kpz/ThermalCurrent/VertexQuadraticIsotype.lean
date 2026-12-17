import Kpz.ThermalCurrent.VertexQuadraticGap
import Kpz.ThermalRegister.CanonicalAdjoint

/-!
# The whole adjoint isotype

Any sum of adjoint vectors can be regrouped as a diagonal sum
over the Lie indices. For an equivariant map, Schur orthogonality
then transfers an estimate on complete multiplets to an estimate on
all such sums, with no loss depending on the multiplicity.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.ThermalCurrent

variable {α : Type} [Fintype α] [DecidableEq α]
    {N d s : ℕ} {G : LieAlg N} {V : Rep G (Fin d)} {h : ℝ}

namespace Quadratic

variable (P : Quadratic V α s h)


open Kpz.ThermalRegister Kpz.ThermalRegister.Casimir

variable {M : Fin N → Mat α}

/-- Membership is the condition that X is a sum of components of
equivariant vectors, one for each selected Lie coordinate. -/
def isotype : Submodule ℂ (Mat α) where
  carrier := {X | ∃ M : Fin N → Fin N → Mat α, (∀ b, P.Vector (M b)) ∧ X = ∑ b, M b b}
  zero_mem' := ⟨fun _ _ => 0,fun _ _ _ => by simp,by simp⟩
  add_mem' := by
    rintro _ _ ⟨M,hM,rfl⟩ ⟨Y,hY,rfl⟩
    refine ⟨fun b a => M b a + Y b a,fun b i j => ?_,by rw [Finset.sum_add_distrib]⟩
    simp only [map_add,hM b i j,hY b i j,smul_add,sum_add_distrib]
  smul_mem' := by
    rintro z _ ⟨M,hM,rfl⟩
    refine ⟨fun b a => z • M b a,fun b i j => ?_,by rw [Finset.smul_sum]⟩
    rw [map_smul,hM b i j,smul_comm z,Finset.smul_sum]
    exact congrArg _ (sum_congr rfl fun _ _ => smul_comm _ _ _)

variable {P}

lemma Vector.mem (hm : P.Vector M) (b : Fin N) : M b ∈ P.isotype := by
  refine ⟨fun a i => if a = b then M i else 0,fun a i j => ?_,by simp⟩
  by_cases ha : a = b
  · simpa [ha] using hm i j
  simp [ha]

lemma spin_mem (P : Quadratic V α s h) (a : Fin N) : P.T a ∈ P.isotype :=
  Vector.mem P.bracket a

lemma isotype_eigen {X : Mat α} (hx : X ∈ P.isotype) :
    laplace P.T X = (G.Cadj:ℂ) • X := by
  obtain ⟨M,hm,rfl⟩ := hx
  simp only [laplace,map_sum]
  rw [Finset.sum_comm,Finset.smul_sum]
  exact sum_congr rfl fun b _ => (hm b).eigen b

lemma isotype_energy {X : Mat α} (hx : X ∈ P.isotype) :
    Casimir.energy P.T X = G.Cadj * hn X^2 :=
  eigen_energy P.hermT (isotype_eigen hx)

variable {β : Type} [Fintype β] [DecidableEq β]
    {L : Mat α →ₗ[ℂ] Mat β} {H : Fin N → Mat β}

def MapsSpin (P : Quadratic V α s h) (H : Fin N → Mat β)
    (L : Mat α →ₗ[ℂ] Mat β) : Prop :=
  ∀ a Z, L (adM (P.T a) Z) = adM (H a) (L Z)

lemma MapsSpin.gram (hL : P.MapsSpin H L) (hh : ∀ a, (H a)ᴴ = H a)
    (hm : P.Vector M) {Y : Fin N → Mat α} (hy : P.Vector Y) :
    ∃ z : ℂ, ∀ b c, pairing (L (M b)) (L (Y c)) = if b = c then z else 0 := by
  let K := Matrix.of fun b c => pairing (L (M b)) (L (Y c))
  have hc (a : Fin N) : K * adjointT G a = adjointT G a * K := by
    ext b c
    have he := ad_symm (hh a) (L (M b)) (L (Y c))
    rw [← hL a,← hL a,hm,hy] at he
    simp only [map_smul,map_sum,pairing_smul,pairing_smul',pairing_sum,pairing_sum',
      Complex.star_def,Complex.conj_I,Complex.conj_ofReal,Finset.mul_sum] at he
    simp only [K,Matrix.mul_apply,Matrix.of_apply,adjointT_apply]
    refine Eq.trans ?_ (he.symm.trans ?_)
    · exact sum_congr rfl fun _ _ => by ring
    refine sum_congr rfl fun j _ => ?_
    rw [G.f_anti23 a j b,Complex.ofReal_neg]
    ring
  obtain ⟨z,hz⟩ := adjointT_irred G K hc
  refine ⟨z,fun b c => ?_⟩
  simpa [K,Matrix.one_apply] using congrArg (fun A => A b c) hz

lemma MapsSpin.norm (hL : P.MapsSpin H L) (hh : ∀ a, (H a)ᴴ = H a)
    (X : Fin N → Fin N → Mat α) (hm : ∀ b, P.Vector (X b)) :
    (N:ℝ) * hn (L (∑ b, X b b))^2 = ∑ b, ∑ c, hn (L (X b c))^2 := by
  have he (b c : Fin N) : pairing (L (X b b)) (L (X c c)) =
      if b = c then pairing (L (X b b)) (L (X b b)) else 0 := by
    obtain ⟨z,hz⟩ := hL.gram hh (hm b) (hm c)
    by_cases h : b = c
    · simp [h]
    simpa [h] using hz b c
  rw [map_sum,← ip_self,ip_sum,Finset.mul_sum]
  refine sum_congr rfl fun b _ => ?_
  obtain ⟨z,hz⟩ := hL.gram hh (hm b) (hm b)
  rw [ip_sum']
  rw [sum_eq_single b]
  · simp only [← ip_self,ip,hz,ite_true,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  · intro c _ hc
    rw [ip,he,ite_eq_right (Ne.symm hc),Complex.zero_re]
  · simp

theorem MapsSpin.lift (hL : P.MapsSpin H L) (hh : ∀ a, (H a)ᴴ = H a)
    (hn' : 0 < N) {A B : ℝ}
    (he : ∀ M, P.Vector M → A * (∑ b, hn (M b)^2) ≤ B * ∑ b, hn (L (M b))^2)
    {X : Mat α} (hx : X ∈ P.isotype) : A * hn X^2 ≤ B * hn (L X)^2 := by
  obtain ⟨M,hm,rfl⟩ := hx
  have hi : P.MapsSpin P.T (LinearMap.id (R:=ℂ)) := fun _ _ => rfl
  have ha : (N:ℝ) * hn (∑ b, M b b)^2 = ∑ b, ∑ c, hn (M b c)^2 :=
    hi.norm P.hermT M hm
  apply le_of_mul_le_mul_left _ (Nat.cast_pos (α:=ℝ) |>.mpr hn')
  rw [mul_left_comm,mul_left_comm _ B,ha,hL.norm hh M hm,Finset.mul_sum,Finset.mul_sum]
  exact sum_le_sum fun b _ => he _ (hm b)

end Quadratic
end Kpz.ThermalCurrent
