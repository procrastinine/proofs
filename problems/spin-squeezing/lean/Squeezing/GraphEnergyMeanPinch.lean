module

public import Squeezing.GraphEnergyThermalGibbs

@[expose] public section

/-!
# A binary projective measurement costs at most log 2 in the variational principle

One may choose a different trial observable for each outcome. The
partition sum of the resulting block diagonal observable is at most
the sum of the two original partition sums by convexity of the
exponential. Neither outcome needs a positive probability.
-/

noncomputable section
namespace Squeezing.GraphEnergy.MeanField
open ChainOperators GuardHilbert HybridCasimir HybridGibbs Conjecture Thermal
  Mixed MixedNoise Velocity.Pointer SpinTraces OAT
open scoped InnerProductSpace

open QuarticThermal.Distance

variable {N : ℕ} {σ G A B P : Op N} {c : ℝ}
  {ι : Type*} [Fintype ι] [Nonempty ι]
  {b : OrthonormalBasis ι ℂ (Space N)} {E : ι → ℝ}

def Capped (G : Op N) (c : ℝ) := ∀ σ : Op N, ∀ d : Density σ, d.entropy + mean σ G ≤ c

theorem capped_iff (hG : G.toLinearMap.IsSymmetric)
    (he : ∀ i, G (b i) = (E i:ℂ) • b i) :
    Capped G c ↔ partition E (-1) ≤ Real.exp c := by
  rw [←Real.log_le_iff_le_exp (partition_pos E (-1))]
  constructor
  · intro h
    have hh := h _ (gibbs_density hG (-1))
    rw [gibbs_entropy hG he,base_mean hG] at hh
    linarith only [hh]
  intro h σ d
  linarith only [d.variational he (-1),h]

theorem Capped.trace (h : Capped G c) (hG : G.toLinearMap.IsSymmetric)
    {κ : Type*} [Fintype κ] (B : OrthonormalBasis κ ℂ (Space N)) :
    ∑ i, Real.exp (expval G (B i)) ≤ Real.exp c := by
  obtain ⟨b,E,he⟩ := eigenbasis G hG
  let : NeZero (2^N) := ⟨by positivity⟩
  simpa only [neg_neg,one_mul] using
    (peierls he B (-1)).trans ((capped_iff hG he).mp h)

def pinch (P A B : Op N) := P*A*P + (1-P)*B*(1-P)

theorem complement (hp : P.toLinearMap.IsSymmetric) :
    ((1:Op N)-P).toLinearMap.IsSymmetric := by
  intro v w
  change ⟪v-P v,w⟫_ℂ = ⟪v,w-P w⟫_ℂ
  rw [inner_sub_left,inner_sub_right]
  exact congrArg (inner ℂ v w - ·) (hp v w)

theorem sandwich_symmetric (hP : P.toLinearMap.IsSymmetric)
    (ha : A.toLinearMap.IsSymmetric) : (P*A*P).toLinearMap.IsSymmetric := by
  intro v w
  exact (hP (A (P v)) w).trans ((ha (P v) (P w)).trans (hP v (A (P w))))

theorem pinch_symmetric (hp : P.toLinearMap.IsSymmetric)
    (ha : A.toLinearMap.IsSymmetric) (hb : B.toLinearMap.IsSymmetric) :
    (pinch P A B).toLinearMap.IsSymmetric :=
  (sandwich_symmetric hp ha).add (sandwich_symmetric (complement hp) hb)

theorem pinch_commute (hp : P*P=P) : Commute (pinch P A B) P := by
  have h₁ : (1-P)*P = 0 := by rw [sub_mul,one_mul,hp,sub_self]
  have h₂ : P*(1-P) = 0 := by rw [mul_sub,mul_one,hp,sub_self]
  change pinch P A B * P = P * pinch P A B
  rw [pinch,add_mul,mul_add,mul_assoc _ P P,hp,mul_assoc _ (1-P) P,h₁,mul_zero,
    ←mul_assoc P (P*A),←mul_assoc P P A,hp,←mul_assoc P ((1-P)*B),←mul_assoc P (1-P),h₂,
    zero_mul,zero_mul]

omit [Nonempty ι] in
theorem projector_eigen (hp : P*P=P) (he : ∀ i, P (b i) = (E i:ℂ) • b i) (i : ι) :
    P (b i) = 0 ∨ P (b i) = b i := by
  have hh := DFunLike.congr_fun hp (b i)
  rw [mul_apply_eq_comp,he,map_smul,he,smul_smul] at hh
  have hx := smul_left_injective ℂ (b.orthonormal.ne_zero i) hh
  have hy : (E i:ℂ)*((E i:ℂ)-1) = 0 := by rw [mul_sub,hx,mul_one,sub_self]
  rcases mul_eq_zero.mp hy with h|h
  · left
    rw [he,h,zero_smul]
  right
  rw [he,sub_eq_zero.mp h,one_smul]

theorem sandwich_form (hp : P.toLinearMap.IsSymmetric) (A : Op N) (v : Space N) :
    expval (P*A*P) v = expval A (P v) :=
  congrArg Complex.re (hp v (A (P v))).symm

theorem pinch_form (hp : P.toLinearMap.IsSymmetric) (A B : Op N) (v : Space N)
    (hv : P v = 0 ∨ P v = v) :
    Real.exp (expval (pinch P A B) v) ≤ Real.exp (expval A v)+Real.exp (expval B v) := by
  rw [pinch,QuarticThermal.form_add,sandwich_form hp,sandwich_form (complement hp),
    sub_apply,one_apply_eq_self]
  have hz (H : Op N) : expval H 0 = 0 := by simp [expval]
  rcases hv with h|h
  · rw [h,hz,zero_add,sub_zero]
    exact le_add_of_nonneg_left (Real.exp_pos _).le
  rw [h,sub_self,hz,add_zero]
  exact le_add_of_nonneg_right (Real.exp_pos _).le

theorem Capped.pinching (ha : Capped A c) (hb : Capped B c)
    (hA : A.toLinearMap.IsSymmetric) (hB : B.toLinearMap.IsSymmetric)
    (hp : P.toLinearMap.IsSymmetric) (h₂ : P*P=P) :
    Capped (pinch P A B) (c+Real.log 2) := by
  let T := pinch P A B
  have hs := pinch_symmetric hp hA hB
  have hc : Commute T P := pinch_commute h₂
  obtain ⟨b,E,m,_,he,hm,_⟩ := Axial.triple_basis (spin_dimension N) T P T hs hp hs hc
    (Commute.refl _) hc.symm
  let : NeZero (2^N) := ⟨by positivity⟩
  rw [capped_iff hs he]
  have hx := Finset.sum_le_sum (s:=Finset.univ) fun i _ =>
    pinch_form hp A B (b i) (projector_eigen h₂ hm i)
  rw [Finset.sum_add_distrib] at hx
  change (∑ i, Real.exp (expval T (b i))) ≤ _ at hx
  simp_rw [level_expval T _ _ (b.norm_eq_one _) (he _)] at hx
  simp only [partition,boltzmann,neg_neg,one_mul,Real.exp_add,Real.exp_log
    (by norm_num : (0:ℝ)<2)]
  linarith only [hx,ha.trace hA b,hb.trace hB b]

end Squeezing.GraphEnergy.MeanField
