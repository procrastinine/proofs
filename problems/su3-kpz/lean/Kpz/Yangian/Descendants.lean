import Kpz.Yangian.Dynkin

/-!
# Identifying the adjoint action from highest-weight data

Pair each lowering word on a highest vector of weight θ with the
same lowering word on the highest root vector under the adjoint
action. The mixed root brackets propagate this relation to all
raising operators. Equality of normalized inner products will then
identify the two actions without choosing an intertwiner.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily

namespace Kpz.Yangian.RootBasis

variable {N d : ℕ} {G : LieAlg N} {V : Rep G (Fin d)}
    {I J : Type*} [Fintype I] [Fintype J] {R : RootBasis V I J}
    {v : One d} {θ : J}

/-- The Cartan eigenvalues at the highest vector agree with those of
the highest root in every root direction. -/
def RootEigen (R : RootBasis V I J) (v : One d) (θ : J) : Prop :=
  ∀ i, R.linearH (R.rootWeight i) * v = (R.values (R.rootWeight i) θ : ℂ) • v

inductive Desc (R : RootBasis V I J) (v : One d) (θ : J) : One d → One d → Prop
  | highest : Desc R v θ v (R.E θ)
  | zero : Desc R v θ 0 0
  | add {X Y U Z} : Desc R v θ X Y → Desc R v θ U Z → Desc R v θ (X + U) (Y + Z)
  | smul (z : ℂ) {X Y} : Desc R v θ X Y → Desc R v θ (z • X) (z • Y)
  | lower (i : J) {X Y} : Desc R v θ X Y → Desc R v θ (R.F i * X) (adM (R.F i) Y)

namespace Desc

variable {X Y U Z : One d}

lemma neg (h : R.Desc v θ X Y) : R.Desc v θ (-X) (-Y) := by
  simpa only [neg_one_smul] using h.smul (-1)

lemma sum {K : Type*} [Fintype K] {X Y : K → One d} (h : ∀ i, R.Desc v θ (X i) (Y i)) :
    R.Desc v θ (∑ i, X i) (∑ i, Y i) := by
  classical
  induction (Finset.univ : Finset K) using Finset.induction_on with
  | empty => rw [Finset.sum_empty,Finset.sum_empty]; exact .zero
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact (h i).add ih

lemma action_sum {K : Type*} [Fintype K] {A : K → One d}
    (h : ∀ i, R.Desc v θ (A i * X) (adM (A i) Y)) :
    R.Desc v θ ((∑ i, A i) * X) (adM (∑ i, A i) Y) := by
  rw [Finset.sum_mul,ad_sum_left]
  exact sum h

lemma commute_lower {A : One d} (j : J) (h : R.Desc v θ (A * X) (adM A Y))
    (hc : R.Desc v θ (adM A (R.F j) * X) (adM (adM A (R.F j)) Y)) :
    R.Desc v θ (A * (R.F j * X)) (adM A (adM (R.F j) Y)) := by
  rw [ad_derivation]
  have he : A * (R.F j * X) = adM A (R.F j) * X + R.F j * (A * X) := by
    rw [ad_apply,sub_mul,mul_assoc,mul_assoc,sub_add_cancel]
  rw [he]
  exact hc.add (h.lower j)

lemma cartan (h : R.Desc v θ X Y) (hv : R.RootEigen v θ) (i : J) :
    R.Desc v θ (R.linearH (R.rootWeight i) * X) (adM (R.linearH (R.rootWeight i)) Y) := by
  induction h with
  | highest => rw [hv i,R.linearH_eig]; exact .smul _ .highest
  | zero => rw [mul_zero,map_zero]; exact .zero
  | add _ _ hx hy => rw [mul_add,map_add]; exact hx.add hy
  | smul z _ hx => rw [mul_smul_comm,map_smul]; exact hx.smul z
  | lower j h ih =>
    apply commute_lower j ih
    have he : adM (R.linearH (R.rootWeight i)) (R.F j) =
        -(R.values (R.rootWeight i) j : ℂ) • R.F j := by
      simp only [linearH,values,ad_sum_left,ad_smul_left,R.eig_lower,Complex.ofReal_sum,
        Complex.ofReal_mul,Finset.sum_smul,smul_smul,smul_neg,neg_smul,Finset.sum_neg_distrib]
    rw [he,smul_mul_assoc,ad_smul_left]
    exact (h.lower j).smul _

lemma diagonal (h : R.Desc v θ X Y) (hv : R.RootEigen v θ) (hV : V.cT ≠ 0) (i : J) :
    R.Desc v θ (adM (R.E i) (R.F i) * X) (adM (adM (R.E i) (R.F i)) Y) := by
  have he : adM (R.E i) (R.F i) =
      ((V.cT : ℂ)⁻¹ * ntr (R.F i * R.E i)) • R.linearH (R.rootWeight i) := by
    unfold rootWeight
    rw [← smul_smul,← R.coroot_formula,inv_smul_smul₀ (by exact_mod_cast hV : (V.cT : ℂ) ≠ 0)]
  rw [he,smul_mul_assoc,ad_smul_left]
  exact (h.cartan hv i).smul _

private lemma ad_neg (A B : One d) : adM (-A) B = -adM A B := by
  rw [ad_skew,map_neg,ad_skew B,neg_neg]

private lemma ad_add (A B C : One d) : adM (A+B) C = adM A C + adM B C := by
  rw [ad_skew,map_add,neg_add,← ad_skew A C,← ad_skew B C]

lemma raise (h : R.Desc v θ X Y) (hv : R.RootEigen v θ) (hV : V.cT ≠ 0)
    (hE : ∀ i, R.E i * v = 0) (hg : R.Grading θ (R.values (R.rootWeight θ))) (i : J) :
    R.Desc v θ (R.E i * X) (adM (R.E i) Y) := by
  induction h generalizing i with
  | highest =>
    have hn (k : J) : R.N i θ k = 0 := by rw [R.anti,hg.high,neg_zero]
    rw [hE,R.raise]
    simp only [hn,Complex.ofReal_zero,zero_smul,Finset.sum_const_zero]
    exact .zero
  | zero => rw [mul_zero,map_zero]; exact .zero
  | add _ _ hx hy => rw [mul_add,map_add]; exact (hx i).add (hy i)
  | smul z _ hx => rw [mul_smul_comm,map_smul]; exact (hx i).smul z
  | lower j h ih =>
    apply commute_lower j (ih i)
    by_cases hij : i = j
    · subst i
      exact h.diagonal hv hV j
    rw [ad_skew (R.E i),RootBrackets.F,R.mixed _ _ (Ne.symm hij),neg_mul,ad_neg]
    apply neg
    apply action_sum
    intro k
    rw [add_mul,smul_mul_assoc,smul_mul_assoc,ad_add,ad_smul_left,ad_smul_left]
    exact ((ih k).smul _).add ((h.lower k).smul _)

private lemma trace_adjoint (A B C : One d) :
    trace ((adM A B)ᴴ * C) = trace (Bᴴ * adM Aᴴ C) := by
  rw [ad_apply,conjTranspose_sub,conjTranspose_mul,conjTranspose_mul,sub_mul,trace_sub,
    ad_apply,mul_sub,trace_sub,← mul_assoc,← mul_assoc,mul_assoc Aᴴ,trace_mul_comm Aᴴ]

private lemma trace_adjoint' (A B C : One d) :
    trace (Bᴴ * adM A C) = trace ((adM Aᴴ B)ᴴ * C) := by
  rw [trace_adjoint,conjTranspose_conjTranspose]

lemma top_pair (h : R.Desc v θ X Y) (hE : ∀ i, R.E i * v = 0)
    (hg : R.Grading θ (R.values (R.rootWeight θ))) :
    trace (vᴴ * v) * trace ((R.E θ)ᴴ * Y) = trace ((R.E θ)ᴴ * R.E θ) * trace (vᴴ * X) := by
  induction h with
  | highest => rw [mul_comm]
  | zero => simp
  | add _ _ hx hy =>
    rw [mul_add,mul_add,trace_add,trace_add,mul_add,mul_add,hx,hy]
  | smul z _ hx =>
    rw [mul_smul_comm,mul_smul_comm,trace_smul,trace_smul,mul_smul_comm,mul_smul_comm,hx]
  | lower i h _ =>
    have hn (k : J) : R.N i θ k = 0 := by rw [R.anti,hg.high,neg_zero]
    have hz : adM (R.E i) (R.E θ) = 0 := by
      rw [R.raise]
      simp only [hn,Complex.ofReal_zero,zero_smul,Finset.sum_const_zero]
    rw [trace_adjoint',RootBrackets.F,conjTranspose_conjTranspose,hz,conjTranspose_zero,
      zero_mul,← mul_assoc vᴴ,← conjTranspose_mul,hE,conjTranspose_zero,zero_mul,
      trace_zero,mul_zero,mul_zero]

lemma gram (h : R.Desc v θ X Y) (hu : R.Desc v θ U Z)
    (hv : R.RootEigen v θ) (hV : V.cT ≠ 0) (hE : ∀ i, R.E i * v = 0)
    (hg : R.Grading θ (R.values (R.rootWeight θ))) :
    trace (vᴴ * v) * trace (Yᴴ * Z) = trace ((R.E θ)ᴴ * R.E θ) * trace (Xᴴ * U) := by
  induction h generalizing U Z with
  | highest => exact hu.top_pair hE hg
  | zero => simp
  | add _ _ hx hy =>
    rw [conjTranspose_add,conjTranspose_add,add_mul,add_mul,trace_add,trace_add,
      mul_add,mul_add,hx hu,hy hu]
  | smul z _ hx =>
    rw [conjTranspose_smul,conjTranspose_smul,smul_mul_assoc,smul_mul_assoc,trace_smul,
      trace_smul,mul_smul_comm,mul_smul_comm,hx hu]
  | lower i h ih =>
    rw [trace_adjoint,conjTranspose_mul,mul_assoc,RootBrackets.F,conjTranspose_conjTranspose]
    exact ih (hu.raise hv hV hE hg i)

open scoped ComplexOrder in
theorem unique (h : R.Desc v θ X Y) (hu : R.Desc v θ X Z)
    (hv : R.RootEigen v θ) (hV : V.cT ≠ 0) (hE : ∀ i, R.E i * v = 0)
    (hg : R.Grading θ (R.values (R.rootWeight θ))) (hn : v ≠ 0) : Y = Z := by
  have hd := h.add hu.neg
  rw [add_neg_cancel,← sub_eq_add_neg] at hd
  have he := hd.gram hd hv hV hE hg
  rw [mul_zero,trace_zero,mul_zero] at he
  exact sub_eq_zero.mp <| trace_conjTranspose_mul_self_eq_zero_iff.mp
    ((mul_eq_zero.mp he).resolve_left (mt trace_conjTranspose_mul_self_eq_zero_iff.mp hn))

end Desc

end Kpz.Yangian.RootBasis
