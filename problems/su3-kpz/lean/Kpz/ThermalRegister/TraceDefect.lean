import Kpz.ThermalRegister.CutMetric

/-!
# One gate under a tracial average

A physical site unused by the input can be passed through the average
with an error controlled by commutators of the gate entries on the
register. The Gibbs weight and the test can use the whole physical
chain. They need only commute with the register.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Kpz.Rows.Finite
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder

namespace Kpz.ThermalTransport.Auxiliary

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
    {H U X Y W : Matrix ι ι ℂ} {P a : κ → Matrix ι ι ℂ} {ε β : ℝ}

/-- The second factor acts on a fresh site. Only the first factor
needs to commute with the density and test. -/
structure FreshGate (H U Y X : Matrix ι ι ℂ) (a P : κ → Matrix ι ι ℂ)
    (ε : ℝ) : Prop where
  expansion : U = ∑ i, a i * P i
  right : U * Uᴴ = 1
  left : Uᴴ * U = 1
  weight : ∀ i, Commute H (a i)
  adjoint : ∀ i, Commute H (a i)ᴴ
  test : ∀ i, Commute Yᴴ (a i)ᴴ
  unused : ∀ i, Commute X (P i)
  unusedAdj : ∀ i, Commute X (P i)ᴴ
  separate : ∀ i j, Commute (P i * (P j)ᴴ) (a j)ᴴ
  contraction : ∀ i, ‖P i‖ ≤ 1
  commutator : ∀ i j, ‖(a j)ᴴ * a i - a i * (a j)ᴴ‖ ≤ ε

namespace FreshGate

lemma cyclic_entry (β : ℝ) (A B R S : Matrix ι ι ℂ)
    (hb : Commute H B) (hy : Commute Y B)
    (hx : Commute X S) (hp : Commute (R*S) B) :
    gibbs H β (Y * (A*R * X * (S*B))) -
    gibbs H β (Y * (A*R * (S*B) * X)) =
    gibbs H β (Y * ((B*A - A*B) * (R*S) * X)) := by
  have e : Y * (A*R * X * (S*B)) = Y * (A * (R*S) * X) * B := by
    simp only [Matrix.mul_assoc,← Matrix.mul_assoc X S,hx.eq]
  have f : A*R * (S*B) = A*B*(R*S) := by
    rw [Matrix.mul_assoc,← Matrix.mul_assoc R,hp.eq,Matrix.mul_assoc]
  rw [e,← gibbs_cycle H B _ β hb,f,← Matrix.mul_assoc,← hy.eq,Matrix.mul_assoc,
    Matrix.sub_mul,Matrix.sub_mul,Matrix.mul_sub,gibbs_sub]
  simp only [Matrix.mul_assoc]

lemma expanded (a P : κ → Matrix ι ι ℂ) (A Z : Matrix ι ι ℂ) (H : Matrix ι ι ℂ) (β : ℝ) :
    gibbs H β (A * turnBy (∑ i, a i * P i) Z) =
    ∑ i, ∑ j, gibbs H β (A * (a i * P i * Z * ((P j)ᴴ * (a j)ᴴ))) := by
  rw [turnBy,conjTranspose_sum,Finset.sum_mul,Finset.sum_mul]
  simp only [conjTranspose_mul,Finset.mul_sum,gibbs_sum]

lemma expanded_base (a P : κ → Matrix ι ι ℂ) (A Z : Matrix ι ι ℂ) (H : Matrix ι ι ℂ) (β : ℝ) :
    gibbs H β (A * ((∑ i, a i * P i) * (∑ i, a i * P i)ᴴ * Z)) =
    ∑ i, ∑ j, gibbs H β (A * (a i * P i * ((P j)ᴴ * (a j)ᴴ) * Z)) := by
  rw [conjTranspose_sum,Finset.sum_mul]
  simp only [conjTranspose_mul,Finset.mul_sum,Finset.sum_mul,gibbs_sum]

lemma expansion_error (h : FreshGate H U Y X a P ε) (β : ℝ)
    (Z A : Matrix ι ι ℂ) (ha : ∀ j, Commute A (a j)ᴴ)
    (hz : ∀ j, Commute Z (P j)ᴴ) :
    gibbs H β (A * turnBy U Z) - gibbs H β (A * Z) =
      ∑ i, ∑ j, gibbs H β (A * (((a j)ᴴ * a i - a i * (a j)ᴴ) * (P i * (P j)ᴴ) * Z)) := by
  have f : gibbs H β (A * Z) = gibbs H β (A * (U * Uᴴ * Z)) := by
    rw [h.right, Matrix.one_mul]
  rw [f,h.expansion,expanded,expanded_base]
  simp only [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  exact cyclic_entry (Y := A) (X := Z) (H := H) β (a i) (a j)ᴴ (P i) (P j)ᴴ
    (h.adjoint j) (ha j) (hz j) (h.separate i j)

def loss (κ : Type) [Fintype κ] (ε : ℝ) := (Fintype.card κ : ℝ)^2 * ε

lemma loss_nonneg (κ : Type) [Fintype κ] (he : 0 ≤ ε) : 0 ≤ loss κ ε :=
  mul_nonneg (sq_nonneg _) he

lemma loss_sum (f : κ → κ → ℂ) {r : ℝ} (h : ∀ i j, ‖f i j‖ ≤ ε * r) :
    ‖∑ i, ∑ j, f i j‖ ≤ loss κ ε * r := by
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _i : κ, ∑ _j : κ, ε * r :=
      Finset.sum_le_sum fun i _ => (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => h i j)
    _ = _ := by simp only [loss,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]; ring

lemma physical (h : FreshGate H U Y X a P ε) (i j : κ) :
    ‖P i * (P j)ᴴ‖ ≤ 1 := by
  apply (norm_mul_le _ _).trans
  rw [Matrix.l2_opNorm_conjTranspose]
  exact (mul_le_of_le_one_right (norm_nonneg _) (h.contraction j)).trans (h.contraction i)

variable [Nonempty ι]

theorem pairing (h : FreshGate H U Y X a P ε) (β : ℝ) (hh : Hᴴ = H) :
    ‖gibbs H β (Yᴴ * turnBy U X) - gibbs H β (Yᴴ * X)‖ ≤
      loss κ ε * (thermalNorm H β Y * thermalNorm H β X) := by
  rw [h.expansion_error β X Yᴴ h.test h.unusedAdj]
  apply loss_sum
  intro i j
  refine (thermalNorm_pair _ _ _ _ hh).trans ?_
  have hc : ‖((a j)ᴴ * a i - a i * (a j)ᴴ) * (P i * (P j)ᴴ)‖ ≤ ε :=
    (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _)
      (h.physical i j)).trans (h.commutator i j))
  rw [mul_left_comm ε]
  exact mul_le_mul_of_nonneg_left ((thermalNorm_left _ _ _ _ hh).trans
    (mul_le_mul_of_nonneg_right hc (thermalNorm_nonneg _ _ _))) (thermalNorm_nonneg _ _ _)

lemma square_term (H D S X : Matrix ι ι ℂ) (β : ℝ) (hh : Hᴴ = H)
    (hd : Commute H D) (hs : Commute S Xᴴ) (he : ‖D‖ ≤ ε) (hi : ‖S‖ ≤ 1) :
    ‖gibbs H β (D * S * (Xᴴ * X))‖ ≤ ε * thermalNorm H β X ^ 2 := by
  rw [Matrix.mul_assoc,gibbs_cycle H D _ β hd,← Matrix.mul_assoc S,hs.eq,
    Matrix.mul_assoc,Matrix.mul_assoc]
  have ht := thermalNorm_right H β X D hh
  rw [imaginary_of_commute _ _ _ hd] at ht
  refine (thermalNorm_pair _ _ _ _ hh).trans ?_
  rw [sq,mul_left_comm ε]
  apply mul_le_mul_of_nonneg_left _ (thermalNorm_nonneg _ _ _)
  exact (thermalNorm_left _ _ _ _ hh).trans ((mul_le_of_le_one_left
    (thermalNorm_nonneg _ _ _) hi).trans (ht.trans
      (mul_le_mul_of_nonneg_right he (thermalNorm_nonneg _ _ _))))

theorem square (h : FreshGate H U Y X a P ε) (β : ℝ) (hh : Hᴴ = H) :
    ‖gibbs H β ((turnBy U X)ᴴ * turnBy U X) - gibbs H β (Xᴴ * X)‖ ≤
      loss κ ε * thermalNorm H β X ^ 2 := by
  have c : ∀ j, Commute Xᴴ (P j)ᴴ := by
    intro j
    simpa only [Commute,SemiconjBy,conjTranspose_mul] using
      congrArg Matrix.conjTranspose (h.unused j).eq.symm
  have r := h.expansion_error β (Xᴴ * X) 1 (fun _ => Commute.one_left _)
    (fun j => (c j).mul_left (h.unusedAdj j))
  simp only [Matrix.one_mul,turnBy_mul h.left,turnBy_star] at r
  rw [r]
  apply loss_sum
  intro i j
  have cx : Commute (P i) Xᴴ := by
    simpa only [Commute,SemiconjBy,conjTranspose_mul,conjTranspose_conjTranspose] using
      congrArg Matrix.conjTranspose (h.unusedAdj i).eq
  exact square_term _ _ _ _ β hh (((h.adjoint j).mul_right (h.weight i)).sub_right
    ((h.weight i).mul_right (h.adjoint j))) (cx.mul_left (c j).symm)
      (h.commutator i j) (h.physical i j)

end FreshGate

/-- A bound on the transferred vector and the error seen by a test.
The factor for a list is the product of the single-gate factors. -/
structure TraceBound (H : Matrix ι ι ℂ) (β : ℝ) (Y X W : Matrix ι ι ℂ) (L : ℝ) : Prop where
  one : 1 ≤ L
  size : thermalNorm H β W ≤ L * thermalNorm H β X
  diff : ‖gibbs H β (Yᴴ * W) - gibbs H β (Yᴴ * X)‖ ≤
    (L-1) * (thermalNorm H β Y * thermalNorm H β X)

namespace TraceBound

variable {L M : ℝ}

lemma refl (H : Matrix ι ι ℂ) (β : ℝ) (Y X : Matrix ι ι ℂ) :
    TraceBound H β Y X X 1 := by
  constructor <;> simp

theorem trans (h : TraceBound H β Y X W L) (g : TraceBound H β Y W U M) :
    TraceBound H β Y X U (M*L) := by
  have hm : 0 ≤ M := zero_le_one.trans g.one
  have hy := thermalNorm_nonneg H β Y
  refine ⟨one_le_mul_of_one_le_of_one_le g.one h.one,?_,?_⟩
  · rw [mul_assoc]
    exact g.size.trans (mul_le_mul_of_nonneg_left h.size hm)
  rw [← sub_add_sub_cancel (gibbs H β (Yᴴ * U)) (gibbs H β (Yᴴ * W))]
  refine (norm_add_le _ _).trans ?_
  refine (add_le_add g.diff h.diff).trans ?_
  calc
    _ ≤ (M-1) * (thermalNorm H β Y * (L * thermalNorm H β X)) +
        (L-1) * (thermalNorm H β Y * thermalNorm H β X) :=
      add_le_add (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left h.size hy) (sub_nonneg.mpr g.one)) le_rfl
    _ = _ := by ring

end TraceBound

theorem FreshGate.bound [Nonempty ι] (h : FreshGate H U Y X a P ε) (β : ℝ)
    (hh : Hᴴ = H) (he : 0 ≤ ε) :
    TraceBound H β Y X (turnBy U X) (1 + FreshGate.loss κ ε) := by
  have hl := FreshGate.loss_nonneg κ he
  refine ⟨le_add_of_nonneg_right hl,?_,?_⟩
  · apply (sq_le_sq₀ (thermalNorm_nonneg _ _ _) (mul_nonneg
      (by linarith : 0 ≤ 1 + FreshGate.loss κ ε) (thermalNorm_nonneg _ _ _))).mp
    have hp := (Complex.re_le_norm _).trans (h.square β hh)
    rw [Complex.sub_re,← thermalNorm_sq _ _ _ hh,← thermalNorm_sq _ _ _ hh] at hp
    rw [mul_pow]
    refine (sub_le_iff_le_add.mp hp).trans ?_
    rw [← add_one_mul,add_comm]
    exact mul_le_mul_of_nonneg_right (le_self_pow₀ (by linarith) (by decide))
      (sq_nonneg _)
  · rw [add_sub_cancel_left]
    exact h.pairing β hh

end Kpz.ThermalTransport.Auxiliary
