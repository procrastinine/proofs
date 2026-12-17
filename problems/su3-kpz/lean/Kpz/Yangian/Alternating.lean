import Kpz.Yangian.VectorWeight

/-!
# Two separate lowerings of an alternating tensor

Suppose a highest vector is represented by an alternating product
of two weight vectors. A projection onto two new weights can receive
a second contribution from interchanging the source factors. A
Cartan direction with equal values on each crossed source and target
weight eliminates exactly this contribution.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily
open scoped Kronecker

namespace Kpz.Yangian

variable {N N' d m : ℕ} {G : LieAlg N} {G' : LieAlg N'}
    {V : Rep G (Fin d)} {W : Rep G' (Fin m)} {I J : Type*} [Fintype I] [Fintype J]
    {R : RootBasis V I J} {A : RootBasis W I J}
    {v : One d} {x y : One m} {ν η : I → ℝ}

namespace RootBasis.HasWeight

lemma lower_orth_start (hx : A.HasWeight x ν) (a : J) : (A.F a * x)ᴴ * x = 0 := by
  apply (hx.lower a).orthogonal hx
  intro he
  obtain ⟨b,hb⟩ := A.nonzero a
  have ha := congrFun he b
  rw [Pi.sub_apply,rootWeight] at ha
  exact hb (by linarith)

lemma lower_orth_cross (hx : A.HasWeight x ν) (hy : A.HasWeight y η) {a : J}
    (he : ν - A.rootWeight a ≠ η) : (A.F a * x)ᴴ * y = 0 :=
  (hx.lower a).orthogonal hy he

lemma lower_pair [DecidableEq J] (hx : A.HasWeight x ν) (hinj : Function.Injective A.rootWeight)
    (a i : J) : trace ((A.F a * x)ᴴ * (A.F i * x)) = if i = a then A.lowerNorm x a else 0 := by
  by_cases hi : i = a
  · subst i; simp [RootBrackets.lowerNorm]
  have he : ν - A.rootWeight a ≠ ν - A.rootWeight i := fun h =>
    hi (hinj (sub_right_inj.mp h.symm))
  rw [ite_eq_right hi,(hx.lower a).orthogonal (hx.lower i) he,trace_zero]

lemma lower_pair_cross (hx : A.HasWeight x ν) (hy : A.HasWeight y η) {a : J}
    {u : I → ℝ} (he : ∑ k, u k * (ν - A.rootWeight a) k = ∑ k, u k * η k)
    {i : J} (hi : A.values u i ≠ 0) : (A.F a * x)ᴴ * (A.F i * y) = 0 := by
  apply (hx.lower a).orthogonal (hy.lower i)
  intro h
  rw [h] at he
  simp only [Pi.sub_apply,rootWeight,mul_sub,Finset.sum_sub_distrib] at he
  apply hi
  rw [values]
  exact sub_right_inj.mp (he.trans (sub_zero _).symm)

end RootBasis.HasWeight

/-- A lowering intertwiner into an alternating tensor square. -/
structure Alternating (R : RootBasis V I J) (v : One d)
    (A : RootBasis W I J) (x y : One m) where
  L : One d →ₗ[ℂ] Two m
  image : L v = x ⊗ₖ y - y ⊗ₖ x
  lower : ∀ i M, L (R.F i * M) = total (A.F i) * L M

namespace Alternating

def pairTrace (P Q : One m) : Two m →ₗ[ℂ] ℂ where
  toFun M := trace ((P ⊗ₖ Q)ᴴ * M)
  map_add' M N := by rw [mul_add,trace_add]
  map_smul' z M := by rw [mul_smul_comm,trace_smul,RingHom.id_apply]

lemma pairTrace_kron (P Q X Y : One m) :
    pairTrace P Q (X ⊗ₖ Y) = trace (Pᴴ * X) * trace (Qᴴ * Y) := by
  change trace ((P ⊗ₖ Q)ᴴ * _) = _
  rw [conjTranspose_kronecker, ← mul_kronecker_mul, trace_kronecker]

lemma total_kron (L X Y : One m) :
    total L * (X ⊗ₖ Y) = (L * X) ⊗ₖ Y + X ⊗ₖ (L * Y) := by
  rw [total_apply,add_mul,← mul_kronecker_mul,← mul_kronecker_mul,one_mul,one_mul]

lemma zero_single {P Q X Y : One m} (hx : Pᴴ * X = 0) (hy : Qᴴ * Y = 0)
    (L : One m) : pairTrace P Q (total L * (X ⊗ₖ Y)) = 0 := by
  rw [total_kron,map_add,pairTrace_kron,pairTrace_kron,hx,hy,trace_zero,mul_zero,zero_mul,zero_add]

lemma two_terms {P Q X Y : One m} (hx : Pᴴ * X = 0) (hy : Qᴴ * Y = 0)
    (L M : One m) : pairTrace P Q (total L * (total M * (X ⊗ₖ Y))) =
    trace (Pᴴ * (L * X)) * trace (Qᴴ * (M * Y)) +
    trace (Pᴴ * (M * X)) * trace (Qᴴ * (L * Y)) := by
  rw [total_kron,mul_add,total_kron,total_kron]
  simp only [map_add,pairTrace_kron,hx,hy,trace_zero,mul_zero,zero_mul,add_zero,
    add_comm]

variable (D : Alternating R v A x y)
    {a b : J} (hx : A.HasWeight x ν) (hy : A.HasWeight y η)
    (ha : ν - A.rootWeight a ≠ η) (hb : η - A.rootWeight b ≠ ν)

include hx hy ha hb

lemma project_one (i : J) : pairTrace (A.F a * x) (A.F b * y) (D.L (R.F i * v)) = 0 := by
  rw [D.lower,D.image,mul_sub,map_sub,zero_single (hx.lower_orth_start a) (hy.lower_orth_start b),
    zero_single (hx.lower_orth_cross hy ha) (hy.lower_orth_cross hx hb),sub_zero]

lemma project_two [DecidableEq J] (hinj : Function.Injective A.rootWeight)
    {u : I → ℝ} (he : ∑ k, u k * (ν - A.rootWeight a) k = ∑ k, u k * η k)
    (hf : ∑ k, u k * (η - A.rootWeight b) k = ∑ k, u k * ν k)
    (i j : J) (hi : A.values u i ≠ 0) :
    pairTrace (A.F a * x) (A.F b * y) (D.L (R.F i * (R.F j * v))) =
      (if i = a ∧ j = b then A.lowerNorm x a * A.lowerNorm y b else 0) +
      (if j = a ∧ i = b then A.lowerNorm x a * A.lowerNorm y b else 0) := by
  rw [D.lower,D.lower,D.image,mul_sub,mul_sub,map_sub,
    two_terms (hx.lower_orth_start a) (hy.lower_orth_start b),
    two_terms (hx.lower_orth_cross hy ha) (hy.lower_orth_cross hx hb),
    hx.lower_pair_cross hy he hi,hy.lower_pair_cross hx hf hi,trace_zero,zero_mul,mul_zero,
    zero_add,sub_zero]
  simp only [hx.lower_pair hinj,hy.lower_pair hinj,mul_ite,ite_mul,zero_mul,mul_zero,← ite_and]
  simp only [and_comm]

variable (hinj : Function.Injective A.rootWeight) {u : I → ℝ}
    (he : ∑ k, u k * (ν - A.rootWeight a) k = ∑ k, u k * η k)
    (hf : ∑ k, u k * (η - A.rootWeight b) k = ∑ k, u k * ν k)

include hinj he hf

theorem project_sum (θ : J) :
    pairTrace (A.F a * x) (A.F b * y) (D.L (∑ i, ∑ j, ((A.values u i : ℂ) * R.N i j θ) •
      (R.F i * (R.F j * v)))) =
      ((A.values u a : ℂ) - A.values u b) * R.N a b θ * (A.lowerNorm x a * A.lowerNorm y b) := by
  classical
  have hp (i j : J) :
      ((A.values u i : ℂ) * R.N i j θ) *
        pairTrace (A.F a * x) (A.F b * y) (D.L (R.F i * (R.F j * v))) =
      ((A.values u i : ℂ) * R.N i j θ) *
        ((if i = a ∧ j = b then A.lowerNorm x a * A.lowerNorm y b else 0) +
        (if i = b ∧ j = a then A.lowerNorm x a * A.lowerNorm y b else 0)) := by
    by_cases hi : A.values u i = 0
    · simp [hi]
    rw [D.project_two hx hy ha hb hinj he hf i j hi]
    simp only [and_comm]
  rw [Finset.sum_comm]
  simp only [map_sum,map_smul,smul_eq_mul,hp,mul_add,Finset.sum_add_distrib,
    ite_and,mul_ite,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,↓reduceIte]
  rw [R.anti b a,Complex.ofReal_neg]
  ring

include D in
theorem not_commuting {θ : J} {w : I → ℝ} (hv : R.Highest v)
    (hg : R.Grading θ (R.values w)) (hV : V.cT ≠ 0)
    (hs : R.w = A.w) (hij : R.N a b θ ≠ 0)
    (hα : A.F a * x ≠ 0) (hβ : A.F b * y ≠ 0) (hd : A.values u a ≠ A.values u b) :
    ¬ R.Commuting := by
  intro hk
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp (hv.eigenline hg hV (hk w u))
  obtain ⟨z,hz⟩ := Submodule.mem_span_singleton.mp (hv.diagonal hV θ)
  have hu : R.values u = A.values u := by unfold RootBasis.values; rw [hs]
  rw [hv.splitting hz.symm,hu] at hc
  have hp := congrArg (pairTrace (A.F a * x) (A.F b * y)) (congrArg D.L hc)
  rw [map_smul,map_sub,map_smul,map_smul,map_sub,map_smul,
    D.project_one hx hy ha hb,smul_zero,smul_zero,zero_sub,
    D.project_sum hx hy ha hb hinj he hf] at hp
  exact (neg_ne_zero.mpr (mul_ne_zero
    (mul_ne_zero (sub_ne_zero.mpr (by exact_mod_cast hd)) (by exact_mod_cast hij))
    (mul_ne_zero (RootBrackets.lowerNorm_ne hα) (RootBrackets.lowerNorm_ne hβ)))) hp.symm

end Alternating

end Kpz.Yangian
