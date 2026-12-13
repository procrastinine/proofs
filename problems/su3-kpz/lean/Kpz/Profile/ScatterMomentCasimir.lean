import Kpz.Profile.ScatterMomentTensor
import Kpz.Profile.LimitProjection

/-!
# Casimir ratio in the exchange equation

In the product of two identical auxiliary registers, A and B denote
the two copies of the spin matrix, including its scalar shift. The
difference and the commutator are insensitive to this shift.
-/

noncomputable section
open Matrix Kpz.CurrentBound Kpz.Lax Kpz.Rows.Gate Kpz.LaxFamily
open scoped Kronecker ComplexConjugate

namespace Kpz.Profile.Cut.Contact

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {n : ℕ} {g : LieAlg n}

omit [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] in
private lemma sub_kronecker (A B : Matrix ι ι ℂ) (C : Matrix κ κ ℂ) :
    (A-B) ⊗ₖ C = A ⊗ₖ C - B ⊗ₖ C := by
  ext ⟨i,x⟩ ⟨j,y⟩
  simp only [kronecker_apply,Matrix.sub_apply,sub_mul]

omit [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] in
private lemma kronecker_sub (A : Matrix ι ι ℂ) (B C : Matrix κ κ ℂ) :
    A ⊗ₖ (B-C) = A ⊗ₖ B - A ⊗ₖ C := by
  ext ⟨i,x⟩ ⟨j,y⟩
  simp only [kronecker_apply,Matrix.sub_apply,mul_sub]

def spin (Q : Fin n → Matrix ι ι ℂ) (T : Fin n → Matrix κ κ ℂ) (c : ℂ) :=
  (2:ℂ) • (∑ i, Q i ⊗ₖ T i) + c • (1 : Matrix (ι × κ) (ι × κ) ℂ)

lemma spin_difference (Q P : Fin n → Matrix ι ι ℂ) (V : Rep g κ) (c : ℂ) :
    normalizedHS (spin Q V.T c - spin P V.T c)^2 =
      4*(V.cT*∑ i, normalizedHS (Q i-P i)^2) := by
  have he : spin Q V.T c-spin P V.T c =
      ((2:ℝ):ℂ) • (∑ i, (Q i-P i) ⊗ₖ V.T i) := by
    simp only [spin,add_sub_add_right_eq_sub,sub_kronecker,Finset.sum_sub_distrib,
      smul_sub,Complex.ofReal_ofNat]
  rw [he,norm_real_smul,norm_tensor_generator]
  norm_num

def firstSpin (A : Rep g ι) := fun i => auxHom ι ι (A.T i)
def lastSpin (A : Rep g ι) := fun i => siteHom ι ι (A.T i)

lemma spin_commutator_mixed {η : Type} [Fintype η] [DecidableEq η]
    (A : Rep g ι) (D : Rep g η) (V : Rep g κ) (c z : ℂ) :
    let X := spin (fun i => auxHom ι η (A.T i)) V.T c
    let Y := spin (fun i => siteHom ι η (D.T i)) V.T z
    X*Y-Y*X = ((4:ℝ):ℂ) • (∑ i : Fin n × Fin n,
      (A.T i.1 ⊗ₖ D.T i.2) ⊗ₖ (V.T i.1*V.T i.2-V.T i.2*V.T i.1)) := by
  let U := ∑ i, auxHom ι η (A.T i) ⊗ₖ V.T i
  let W := ∑ i, siteHom ι η (D.T i) ⊗ₖ V.T i
  have he : U*W-W*U = ∑ i : Fin n × Fin n,
      (A.T i.1 ⊗ₖ D.T i.2) ⊗ₖ (V.T i.1*V.T i.2-V.T i.2*V.T i.1) := by
    unfold U W
    rw [Finset.sum_mul,Finset.mul_sum _ (fun i => auxHom ι η (A.T i) ⊗ₖ V.T i) _,
      Fintype.sum_prod_type,← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum,Finset.sum_mul,←Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [auxHom_apply,siteHom_apply,← mul_kronecker_mul,
      Matrix.mul_one,Matrix.one_mul,kronecker_sub]
  dsimp only
  rw [←he,Complex.ofReal_ofNat,show (4:ℂ) = 2*2 by norm_num,←smul_smul]
  change ((2:ℂ) • U + c • 1)*((2:ℂ) • W + z • 1) -
      ((2:ℂ) • W + z • 1)*((2:ℂ) • U + c • 1) = _
  simp only [Matrix.add_mul,Matrix.mul_add,smul_mul_smul_comm,Matrix.one_mul,Matrix.mul_one,
    mul_comm c (2:ℂ),mul_comm z (2:ℂ),mul_comm z c,smul_sub,smul_smul]
  abel

lemma norm_spin_commutator_mixed {η : Type} [Fintype η] [DecidableEq η]
    (A : Rep g ι) (D : Rep g η) (V : Rep g κ) (c z : ℂ) :
    let X := spin (fun i => auxHom ι η (A.T i)) V.T c
    let Y := spin (fun i => siteHom ι η (D.T i)) V.T z
    normalizedHS (X*Y-Y*X)^2 = 16*((A.cT*D.cT)*(n*(g.Cadj*V.cT))) := by
  dsimp only
  rw [spin_commutator_mixed,norm_real_smul,norm_tensor_generator_mixed,norm_commutator_sum]
  norm_num

lemma spin_commutator (A : Rep g ι) (V : Rep g κ) (c : ℂ) :
    let X := spin (firstSpin A) V.T c
    let Y := spin (lastSpin A) V.T c
    X*Y-Y*X = ((4:ℝ):ℂ) • (∑ i : Fin n × Fin n,
      (A.T i.1 ⊗ₖ A.T i.2) ⊗ₖ (V.T i.1*V.T i.2-V.T i.2*V.T i.1)) :=
  spin_commutator_mixed A A V c c

lemma norm_spin_commutator (A : Rep g ι) (V : Rep g κ) (c : ℂ) :
    let X := spin (firstSpin A) V.T c
    let Y := spin (lastSpin A) V.T c
    normalizedHS (X*Y-Y*X)^2 = 16*(A.cT^2 * (n * (g.Cadj*V.cT))) := by
  dsimp only
  rw [spin_commutator,norm_real_smul,norm_tensor_generator_pair,norm_commutator_sum]
  norm_num

variable [Nonempty ι]

lemma norm_spin_single (A : Rep g ι) (i : Fin n) :
    normalizedHS (firstSpin A i-lastSpin A i)^2 = 2*A.cT := by
  have ht : tauA ((lastSpin A i)ᴴ*firstSpin A i) = 0 := by
    rw [firstSpin,lastSpin,auxHom_apply,siteHom_apply,conjTranspose_kronecker,
      ←mul_kronecker_mul,conjTranspose_one,Matrix.one_mul,Matrix.mul_one,trace_tensor]
    change ntr (A.T i) * _ = _
    rw [A.ntr_T,zero_mul]
  rw [normalizedHS_sub_sq,ht,firstSpin,lastSpin,norm_auxiliary,norm_site,normalizedHS_sq,
    tau_generator,ite_eq_left rfl,Complex.ofReal_re,Complex.zero_re]
  ring

lemma norm_spin_difference (A : Rep g ι) (V : Rep g κ) (c : ℂ) :
    normalizedHS (spin (firstSpin A) V.T c - spin (lastSpin A) V.T c)^2 =
      8*V.cT*n*A.cT := by
  rw [spin_difference]
  simp only [norm_spin_single,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

theorem commutator_ratio (A : Rep g ι) (V : Rep g κ) (c : ℂ) :
    let X := spin (firstSpin A) V.T c
    let Y := spin (lastSpin A) V.T c
    normalizedHS (X*Y-Y*X)^2 = (2*g.Cadj*A.cT)*normalizedHS (X-Y)^2 := by
  dsimp only
  rw [norm_spin_commutator,norm_spin_difference]
  ring

end Kpz.Profile.Cut.Contact
