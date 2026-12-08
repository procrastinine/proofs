import Kpz.Experiment.MeasurementCharge
import Kpz.Experiment.FiniteChain

/-! Finite charge rotations and the two-site operator induced by a counting twist. -/
noncomputable section
open Matrix Finset NormedSpace
open scoped Matrix.Norms.Operator ComplexConjugate
namespace Kpz.Experiment

open Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite Kpz.Setting
open Kpz.Lax
variable {d n : ℕ} [NeZero d]

section Rotation
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Charge rotation `exp(iλQ)`. -/
def chargeRotation (Q : Matrix ι ι ℂ) (u : ℝ) := exp (((u:ℂ)*Complex.I) • Q)

lemma chargeRotation_add (Q : Matrix ι ι ℂ) (u v : ℝ) :
    chargeRotation Q (u+v) = chargeRotation Q u*chargeRotation Q v := by
  unfold chargeRotation; rw [Complex.ofReal_add,add_mul,add_smul]
  exact Matrix.exp_add_of_commute _ _ (((Commute.refl _).smul_left _).smul_right _)

lemma rotation_inverse (Q : Matrix ι ι ℂ) (u : ℝ) : chargeRotation Q u*chargeRotation Q (-u)=1 := by
  rw [←chargeRotation_add,add_neg_cancel]; simp [chargeRotation,NormedSpace.exp_zero]

lemma rotation_adjoint {Q : Matrix ι ι ℂ} (hQ : Q.IsHermitian) (u : ℝ) :
    (chargeRotation Q u)ᴴ = chargeRotation Q (-u) := by
  unfold chargeRotation
  rw [←Matrix.exp_conjTranspose,Matrix.conjTranspose_smul,hQ.eq]
  congr 2; simp

lemma rotation_sum {B Q : Matrix ι ι ℂ} (hc : Commute B Q) (u : ℝ) :
    chargeRotation (B+Q) u = chargeRotation B u*chargeRotation Q u := by
  unfold chargeRotation; rw [smul_add]; exact Matrix.exp_add_of_commute _ _ ((hc.smul_left _).smul_right _)

lemma rotation_commutes {Q A : Matrix ι ι ℂ} (h : Commute Q A) (u : ℝ) :
    Commute (chargeRotation Q u) A := (h.smul_left _).exp_left

/-- Conjugating by the finite charge rotation. -/
def twistAction (Q : Matrix ι ι ℂ) (u : ℝ) (A : Matrix ι ι ℂ) :=
  chargeRotation Q u*A*chargeRotation Q (-u)

lemma twistAction_fixed {Q A : Matrix ι ι ℂ} (h : Commute Q A) (u : ℝ) : twistAction Q u A=A := by
  rw [twistAction,(rotation_commutes h u).eq,Matrix.mul_assoc,rotation_inverse,Matrix.mul_one]

lemma twistAction_add (Q : Matrix ι ι ℂ) (u : ℝ) (A B : Matrix ι ι ℂ) :
    twistAction Q u (A+B)=twistAction Q u A+twistAction Q u B := by
  simp [twistAction,Matrix.mul_add,Matrix.add_mul]

private lemma twistAction_addCharge {B Q : Matrix ι ι ℂ} (hc : Commute B Q) (u : ℝ) (P : Matrix ι ι ℂ) :
    twistAction (B+Q) u P = twistAction Q u (twistAction B u P) := by
  unfold twistAction
  rw [rotation_sum hc (-u),show chargeRotation (B+Q) u=chargeRotation Q u*chargeRotation B u by
    rw [add_comm B Q,rotation_sum hc.symm]]
  simp only [Matrix.mul_assoc]

end Rotation

lemma rotation_loc {L : ℕ} (i : Fin L) (q : Matrix (Fin d) (Fin d) ℂ) (u : ℝ) :
    chargeRotation (loc i q) u = loc i (chargeRotation q u) := by
  symm; change locAlg i (exp _) = _
  calc _ = exp (locAlg i (((u:ℂ)*Complex.I) • q)) := NormedSpace.map_exp (locAlg i)
             (locAlg i).toLinearMap.continuous_of_finiteDimensional _
       _ = _ := by rw [map_smul]; rfl

/-- Counting twist of the Hamiltonian minus the open-chain SWAP Hamiltonian. -/
def twistDifference (q : Matrix (Fin d) (Fin d) ℂ) (n : ℕ) (u : ℝ) :=
  twistAction (leftCharge q n) u (HI d (2*n))-HI d (2*n)

/-- A two-site matrix, independent of the finite volume, supported on the central bond. -/
def cutTwistLocal (q : Matrix (Fin d) (Fin d) ℂ) (u : ℝ) : Matrix (Cfg d 2) (Cfg d 2) ℂ :=
  loc (0:Fin 2) (chargeRotation q u)*Psw 0 1*loc (0:Fin 2) (chargeRotation q (-u))-Psw 0 1

lemma prefix_commutes_loc {L i : ℕ} (hi : i < L) (q : Matrix (Fin d) (Fin d) ℂ) :
    Commute (prefixCharge q L i) (loc ⟨i,hi⟩ q) := by
  unfold prefixCharge; apply Commute.sum_left
  intro j hj; have hji := mem_range.mp hj
  rw [dif_pos (by omega : j < L)]
  exact loc_comm (fun e => (by have := congrArg Fin.val e; simp at this; omega)) _ _

lemma prefix_commutes_swap {L i : ℕ} (hi : i+1 < L) (q : Matrix (Fin d) (Fin d) ℂ) :
    Commute (prefixCharge q L i) (Psw ⟨i,by omega⟩ ⟨i+1,hi⟩) := by
  unfold prefixCharge; apply Commute.sum_left
  intro j hj; have hji := mem_range.mp hj
  rw [dif_pos (by omega : j < L)]
  have h₀ : (⟨j,by omega⟩ : Fin L) ≠ ⟨i,by omega⟩ := by intro e; have := congrArg Fin.val e; simp at this; omega
  have h₁ : (⟨j,by omega⟩ : Fin L) ≠ ⟨i+1,hi⟩ := by intro e; have := congrArg Fin.val e; simp at this; omega
  exact (swap_comm_of (comm_loc_of_ne h₀ q) (comm_loc_of_ne h₁ q)).symm

private lemma prefix_twist {L i : ℕ} (hi : i+1 < L) (q : Matrix (Fin d) (Fin d) ℂ) (u : ℝ) :
    twistAction (prefixCharge q L (i+1)) u (HI d L)-HI d L =
      twistAction (loc (⟨i,by omega⟩ : Fin L) q) u (Psw (⟨i,by omega⟩ : Fin L) ⟨i+1,hi⟩) -
        Psw (⟨i,by omega⟩ : Fin L) ⟨i+1,hi⟩ := by
  let Q := loc (⟨i,by omega⟩ : Fin L) q
  let P := Psw (d:=d) (⟨i,by omega⟩ : Fin L) ⟨i+1,hi⟩
  let B := prefixCharge q L i
  let A := prefixCharge q L (i+1)
  have e : A=B+Q := by simp [A,B,Q,prefixCharge,sum_range_succ,show i<L by omega]
  have hBP : Commute B P := prefix_commutes_swap hi q
  have hBQ : Commute B Q := prefix_commutes_loc (by omega) q
  have hcomm : HI d L*A-A*HI d L = P*Q-Q*P := by
    have h := prefix_continuity q i hi
    have he : P*Q=loc (⟨i+1,hi⟩ : Fin L) q*P :=
      (loc'_mul_Psw (fin_ne_succ' hi) q).symm
    apply (smul_right_injective _ Complex.I_ne_zero)
    rw [he]
    change Complex.I • (_*prefixCharge q L (i+1)-_ * _) = _
    rw [h,jcur,Matrix.sub_mul,←smul_neg]
    congr 1; abel
  have hrest : Commute A (HI d L-P) := by
    show A*_= _*A
    have hb := hBP.eq
    rw [e,Matrix.add_mul,Matrix.mul_add] at hcomm ⊢
    simp only [Matrix.mul_sub,Matrix.sub_mul,Matrix.add_mul,Matrix.mul_add] at *
    linear_combination (norm := abel) -hcomm - hb
  have hs : twistAction A u (HI d L) = (HI d L-P)+twistAction Q u P := by
    conv_lhs => rw [show HI d L = (HI d L-P)+P by abel]
    rw [twistAction_add,twistAction_fixed hrest,e,twistAction_addCharge hBQ,twistAction_fixed hBP]
  change twistAction A u (HI d L)-HI d L=twistAction Q u P-P
  rw [hs]; abel

/-- Exact matrix padding formula on any interval with `2n` sites and the cut after the first `n`. -/
theorem padded_twistDifference (q : Matrix (Fin d) (Fin d) ℂ) (n : ℕ) (hn : 0 < n) (u : ℝ) (b : ℤ) :
    twistDifference q n u = padL d b (2*n) (n-1) 2 (cutTwistLocal q u) := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have hi : i+1 < 2*(i+1) := by omega
  have hL : i+2 ≤ 2*(i+1) := by omega
  change twistAction (prefixCharge q (2*(i+1)) (i+1)) u _ - _ = _
  rw [prefix_twist hi q u]
  simp only [twistAction,rotation_loc,cutTwistLocal,
    map_sub,padL_mul hL,Nat.add_sub_cancel,Nat.succ_sub_one]
  rw [padL_loc hL b (0:Fin 2) ⟨i,by omega⟩ (by simp),
    padL_loc hL b (0:Fin 2) ⟨i,by omega⟩ (by simp),
    padL_Psw hL b (0:Fin 2) 1 ⟨i,by omega⟩ ⟨i+1,by omega⟩ (by simp) (by simp)]

/-- In the physical bond-centered exhaustion the counting perturbation is one fixed local observable. -/
theorem emb_twistDifference (q : Matrix (Fin d) (Fin d) ℂ) (n : ℕ) (hn : 0 < n) (u : ℝ) :
    emb (1-(n:ℤ)) (2*n) (twistDifference q n u) = emb 0 2 (cutTwistLocal q u) := by
  rw [padded_twistDifference q n hn u (1-(n:ℤ)),emb_padL (by omega)]
  congr 1; omega

end Kpz.Experiment

