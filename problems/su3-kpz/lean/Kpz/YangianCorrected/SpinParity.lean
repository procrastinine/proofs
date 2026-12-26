import Kpz.YangianCorrected.SpinChart

/-!
# The central sign of a spin representation

The central element of order two acts on a tensor product of doublets
by the parity of its length. On a window where it acts as a scalar
this determines the parity of every nonzero chart.
-/

noncomputable section
open Matrix Finset
open scoped Kronecker
namespace Kpz.Yangian.Corrected.Spin
open Fundamental

variable {ω ω' κ : Type} [Fintype ω] [DecidableEq ω] [Fintype ω'] [DecidableEq ω'] [Fintype κ] [DecidableEq κ]
  {S : Triple (Matrix ω ω ℂ)} {S' : Triple (Matrix ω' ω' ℂ)}
  {C : Type*} [CommRing C] [Algebra ℂ C] {a : Block C}

theorem Atlas.fits (A : Atlas S) (ha : a 0 0*a 1 1-a 0 1*a 1 0 = 1)
    {X : Matrix ω (κ → Fin 2) ℂ} (hx : ∀ i, S i*X = X*whole κ (T i)) :
    A.action a*extend C X = extend C X*tensor fun _ => a := by
  have hc (e : A.E) : tensor (fun _ => a)*extend C ((A.chart e).p*X) =
      extend C ((A.chart e).p*X)*tensor fun _ => a := by
    refine Respects.natural (respects_of_spin fun i => ?_) ha
    rw [← Matrix.mul_assoc,(A.chart e).target,Matrix.mul_assoc,hx,Matrix.mul_assoc]
  rw [Atlas.action,Matrix.sum_mul]
  calc _ = ∑ e, extend C ((A.chart e).q*(A.chart e).p)*extend C X*tensor fun _ => a := by
        refine sum_congr rfl fun e _ => ?_
        rw [Matrix.mul_assoc,← extend_mul,Matrix.mul_assoc,hc,extend_mul,extend_mul]
        simp only [Matrix.mul_assoc]
    _ = _ := by rw [← Matrix.sum_mul,← Matrix.sum_mul,← extend_sum,A.covers,extend_one,Matrix.one_mul]

theorem Atlas.action_mul (A : Atlas S) (ha : a 0 0*a 1 1-a 0 1*a 1 0 = 1) (b : Block C) (hb : b 0 0*b 1 1-b 0 1*b 1 0 = 1) :
    A.action a*A.action b = A.action (a*b) := by
  refine A.action_of_fits fun e => ?_
  rw [Matrix.mul_assoc]
  have hh : A.action b*extend C (A.chart e).q = extend C (A.chart e).q*tensor fun _ => b := by
    exact A.fits hb (A.chart e).source
  rw [hh,← Matrix.mul_assoc,A.fits ha (A.chart e).source,Matrix.mul_assoc,← tensor_mul]
  rfl

theorem Atlas.action_one (A : Atlas S) : A.action (1 : Block C) = 1 := by
  symm
  refine A.action_of_fits fun e => ?_
  rw [Matrix.one_mul,show (fun _ : (A.chart e).κ => (1:Block C)) = 1 from rfl,tensor_one,Matrix.mul_one]

theorem central_det : (-(1:Block ℂ)) 0 0*(-(1:Block ℂ)) 1 1-
    (-(1:Block ℂ)) 0 1*(-(1:Block ℂ)) 1 0 = 1 := by simp

theorem tensor_central (κ : Type) [Fintype κ] [DecidableEq κ] :
    tensor (fun _ : κ => -(1:Block ℂ)) = (-1:ℂ)^Fintype.card κ • (1:Matrix (κ → Fin 2) (κ → Fin 2) ℂ) := by
  rw [← tensor_one (κ:=κ)]
  ext x y
  simp only [tensor,Matrix.of_apply,Matrix.neg_apply,Finset.prod_neg,Finset.card_univ,Matrix.smul_apply,smul_eq_mul,Pi.one_apply]

theorem extend_self {m n : Type} (X : Matrix m n ℂ) : extend ℂ X = X := by ext; simp

/-- The sign is the same on all sectors. -/
def Pure (S : Triple (Matrix ω ω ℂ)) (n : ℕ) : Prop :=
  ∃ A : Atlas S, A.action (-(1:Block ℂ)) = (-1:ℂ)^n • (1:Matrix ω ω ℂ)

theorem Pure.central {n : ℕ} (hp : Pure S n) (A : Atlas S) :
    A.action (-(1:Block ℂ)) = (-1:ℂ)^n • (1:Matrix ω ω ℂ) := by
  obtain ⟨B,h⟩ := hp
  exact (A.unique B central_det).trans h

theorem Pure.chart {n : ℕ} (hp : Pure S n) (A : Atlas S) (e : A.E) (he : (A.chart e).q ≠ 0) :
    Even n ↔ Even (Fintype.card (A.chart e).κ) := by
  have h := A.fits central_det (A.chart e).source
  rw [hp.central A,extend_self,tensor_central,Matrix.smul_mul,Matrix.one_mul,Matrix.mul_smul,Matrix.mul_one] at h
  have h' := smul_left_injective ℂ he h
  rw [neg_one_pow_eq_ite,neg_one_pow_eq_ite] at h'
  split_ifs at h' <;> norm_num at h'
  all_goals tauto

theorem Pure.pair {m n : ℕ} (hp : Pure S m) (hq : Pure S' n) :
    Pure (pairSpin S S') (m+n) := by
  obtain ⟨A,hA⟩ := hp
  obtain ⟨B,hB⟩ := hq
  refine ⟨A.pair B,?_⟩
  rw [A.pair_action B,hA,hB,smul_kronecker,kronecker_smul,one_kronecker_one,smul_smul,pow_add]

end Kpz.Yangian.Corrected.Spin
