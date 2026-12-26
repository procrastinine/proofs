import Kpz.YangianCorrected.RotorSpin

/-!
# Two commuting spins at a doublet

The rows of two spins at a doublet site are linear in their
rapidities. If a matrix commutes with the total spin, one linear
relation between the first spin and the cross product of the two
spins is enough for it to exchange the rows. The matrix enters
through this relation only, and the rapidities through their
difference.
-/

noncomputable section
open Matrix hiding scalar
open Finset Complex

namespace Kpz.Yangian.Corrected
open Fundamental Rotor Cartesian
attribute [local instance 100] LieRing.ofAssociativeRing

namespace SpinPair
variable {A : Type*} [Ring A] [Algebra ℂ A] {S T : Cartesian A} {M : A}

lemma pauli_combine (a b c e : ℂ) (X Y Z W : Cartesian A) :
    pauli (fun i => a • X i+b • Y i+c • Z i+e • W i) = a • pauli X+b • pauli Y+c • pauli Z+e • pauli W := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [pauli,Matrix.add_apply,Matrix.smul_apply,Matrix.of_apply,Matrix.cons_val',Matrix.cons_val_zero,
      Matrix.cons_val_one,Matrix.cons_val_fin_one,Fin.zero_eta,Fin.mk_one] <;> module

lemma scalar_pauli (M : A) (Z : Cartesian A) : scalar M*pauli Z = pauli fun i => M*Z i := by
  ext i j
  rw [Matrix.mul_apply,Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp [scalar,pauli,mul_add,mul_sub]

lemma pauli_scalar (M : A) (Z : Cartesian A) : pauli Z*scalar M = pauli fun i => Z i*M := by
  ext i j
  rw [Matrix.mul_apply,Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp [scalar,pauli,add_mul,sub_mul]

lemma pauli_mul (S T : Cartesian A) : pauli S*pauli T = scalar (∑ a, S a*T a)+I • pauli (cross S T) := by
  have hI (x : A) : I • I • x = -x := by rw [smul_smul,I_mul_I,neg_one_smul]
  ext i j
  rw [Matrix.mul_apply,Fin.sum_univ_two,Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;>
    simp [scalar,pauli,cross,add_mul,sub_mul,mul_add,mul_sub,smul_add,smul_sub,hI] <;> abel

lemma pauli_mul_flip (h : ∀ a b, Commute (S a) (T b)) :
    pauli T*pauli S = scalar (∑ a, S a*T a)-I • pauli (cross S T) := by
  have h₁ : cross T S = fun i => (-1:ℂ) • cross S T i+(0:ℂ) • S i+(0:ℂ) • S i+(0:ℂ) • S i := by
    funext i
    have e (a b : Fin 3) : T a*S b = S b*T a := (h b a).eq.symm
    fin_cases i <;> simp [cross,e]
  rw [pauli_mul,h₁,pauli_combine,zero_smul,add_zero,add_zero,add_zero,neg_one_smul,smul_neg,← sub_eq_add_neg]
  congr 2
  exact sum_congr rfl fun a _ => (h a a).eq.symm

/-- The row of a spin with a scalar part. -/
def line (x : ℂ) (S : Cartesian A) : Block A := (x+I/2) • 1+I • pauli S

/-- The relation needed for the exchange at rapidity difference `δ`. -/
structure Links (S T : Cartesian A) (δ : ℂ) (M : A) : Prop where
  total : ∀ a, Commute M (S a+T a)
  relation : ∀ a, (δ • S a-cross S T a)*M = M*(δ • S a+cross S T a)

variable (h : ∀ a b, Commute (S a) (T b))
include h

theorem dot_commute (hs : ∃ z : ℂ, ∑ a, S a*S a = z • 1) (ht : ∃ z : ℂ, ∑ a, T a*T a = z • 1)
    (hm : ∀ a, Commute M (S a+T a)) : Commute M (∑ a, S a*T a) := by
  obtain ⟨z,hz⟩ := hs
  obtain ⟨w,hw⟩ := ht
  have e : ∑ a, S a*T a = (2:ℂ)⁻¹ • (∑ a, (S a+T a)*(S a+T a)-(z+w) • 1) := by
    have hh : ∑ a, (S a+T a)*(S a+T a) = ∑ a, S a*S a+∑ a, T a*T a+(2:ℂ) • ∑ a, S a*T a := by
      rw [Finset.smul_sum,← sum_add_distrib,← sum_add_distrib]
      refine sum_congr rfl fun a _ => ?_
      rw [add_mul,mul_add,mul_add,(h a a).eq,two_smul]
      abel
    rw [hh,hz,hw]
    module
  rw [e]
  exact ((Commute.sum_right _ _ _ fun a _ => (hm a).mul_right (hm a)).sub_right
    ((Commute.one_right M).smul_right _)).smul_right _

theorem Links.exchange {δ x y : ℂ} (k : Links S T δ M) (hd : Commute M (∑ a, S a*T a)) (hx : x-y = δ) :
    scalar M*(line x S*line y T) = line y T*line x S*scalar M := by
  have e₁ : line x S*line y T = ((x+I/2)*(y+I/2)) • 1+((x+I/2)*I) • pauli T+((y+I/2)*I) • pauli S-
      (scalar (∑ a, S a*T a)+I • pauli (cross S T)) := by
    rw [← pauli_mul]
    simp only [line,add_mul,mul_add,smul_mul_smul_comm,one_mul,mul_one,I_mul_I]
    module
  have e₂ : line y T*line x S = ((x+I/2)*(y+I/2)) • 1+((x+I/2)*I) • pauli T+((y+I/2)*I) • pauli S-
      (scalar (∑ a, S a*T a)-I • pauli (cross S T)) := by
    rw [← pauli_mul_flip h]
    simp only [line,add_mul,mul_add,smul_mul_smul_comm,one_mul,mul_one,I_mul_I]
    module
  have hdot : scalar M*scalar (∑ a, S a*T a) = scalar (∑ a, S a*T a)*scalar M := by
    ext i j
    rw [Matrix.mul_apply,Matrix.mul_apply,Fin.sum_univ_two,Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [scalar,hd.eq]
  have hp : pauli (fun a => ((x+I/2)*I) • (M*T a)+((y+I/2)*I) • (M*S a)+(-I) • (M*cross S T a)+(0:ℂ) • S a) =
      pauli (fun a => ((x+I/2)*I) • (T a*M)+((y+I/2)*I) • (S a*M)+I • (cross S T a*M)+(0:ℂ) • S a) := by
    congr 1
    funext a
    have h₁ := (k.total a).eq
    have h₂ := k.relation a
    simp only [mul_add,add_mul,sub_mul,smul_mul_assoc,mul_smul_comm] at h₁ h₂
    have h₃ : x = y+δ := by rw [← hx]; ring
    subst h₃
    linear_combination (norm := module) ((y+δ+I/2)*I) • h₁+I • h₂
  rw [pauli_combine,pauli_combine,zero_smul,add_zero,add_zero] at hp
  rw [e₁,e₂]
  generalize (x+I/2)*(y+I/2) = c at *
  simp only [mul_sub (scalar M),sub_mul _ _ (scalar M),mul_add (scalar M),add_mul _ _ (scalar M),mul_smul_comm,
    smul_mul_assoc,mul_one,one_mul,scalar_pauli,pauli_scalar,hdot]
  linear_combination (norm := module) hp

omit h in
/-- The inverse exchanges the two spins in the opposite order. -/
theorem Links.flip {δ : ℂ} (h : ∀ a b, Commute (S a) (T b)) {W : A} (k : Links S T δ M)
    (h₁ : W*M = 1) (h₂ : M*W = 1) : Links T S (-δ) W where
  total a := by
    have e := (k.total a).eq
    change W*(T a+S a) = (T a+S a)*W
    calc W*(T a+S a) = W*((S a+T a)*(M*W)) := by rw [h₂,mul_one,add_comm]
      _ = W*(M*(S a+T a))*W := by rw [e]; simp only [mul_assoc]
      _ = (T a+S a)*W := by rw [← mul_assoc,h₁,one_mul,add_comm]
  relation a := by
    have hf : cross T S a = -cross S T a := by
      have e (a b : Fin 3) : T a*S b = S b*T a := (h b a).eq.symm
      fin_cases a <;> simp [cross,e]
    have e := k.relation a
    have t := (k.total a).eq
    have hw : W*(S a+T a) = (S a+T a)*W := by
      calc W*(S a+T a) = W*((S a+T a)*(M*W)) := by rw [h₂,mul_one]
        _ = W*(M*(S a+T a))*W := by rw [t]; simp only [mul_assoc]
        _ = (S a+T a)*W := by rw [← mul_assoc,h₁,one_mul]
    have g : W*(δ • S a-cross S T a) = (δ • S a+cross S T a)*W := by
      calc W*(δ • S a-cross S T a) = W*((δ • S a-cross S T a)*(M*W)) := by rw [h₂,mul_one]
        _ = W*(M*(δ • S a+cross S T a))*W := by rw [← e]; simp only [mul_assoc]
        _ = _ := by rw [← mul_assoc,h₁,one_mul]
    rw [hf]
    simp only [mul_add,add_mul,sub_mul,mul_sub,smul_mul_assoc,mul_smul_comm,mul_neg,neg_mul] at g hw ⊢
    linear_combination (norm := module) δ • hw-g

end SpinPair
end Kpz.Yangian.Corrected
