import Kpz.Yangian.RootSpan

/-!
# Restricting the root obstruction to a Levi subdiagram

The height outside a chosen subdiagram is additive and nonnegative
on positive roots, and vanishes precisely on its own positive roots.
If all raising operators of positive height kill a vector of an
irreducible summand, they kill that whole summand. Indeed the
corresponding kernel is stable under both root directions inside
the diagram. This lets us transfer the Cartan commutation obstruction
without assuming a bond on the smaller representation.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily

namespace Kpz.Yangian

variable {N M d m : ℕ} {G : LieAlg N} {G' : LieAlg M}
    {V : Rep G (Fin d)} {W : Rep G' (Fin m)}
    {I J I' J' : Type*} [Fintype I] [Fintype J] [Fintype I'] [Fintype J']
    {R : RootBasis V I J} {S : RootBasis W I' J'}

namespace RootBasis

def linearH (R : RootBasis V I J) (u : I → ℝ) : One d :=
  ∑ a, (u a : ℂ) • R.H a

lemma linearH_single [DecidableEq I] (R : RootBasis V I J) (a : I) :
    R.linearH (Pi.single a 1) = R.H a := by
  simp [linearH,Pi.single_apply,ite_smul]

lemma linearH_eig (R : RootBasis V I J) (u : I → ℝ) (i : J) :
    adM (R.linearH u) (R.E i) = (R.values u i : ℂ) • R.E i := by
  simp only [linearH,values,ad_sum_left,ad_smul_left,R.eig,Complex.ofReal_sum,
    Complex.ofReal_mul,Finset.sum_smul,smul_smul]

/-- Pairwise commutation of the weighted operators is an intrinsic
restriction on a representation. -/
def Commuting (R : RootBasis V I J) : Prop :=
  ∀ u v, R.K (R.values u) * R.K (R.values v) = R.K (R.values v) * R.K (R.values u)

end RootBasis

/-- A Levi subrepresentation in matrix coordinates. The embedding
need not preserve the identity. A corner associated to an isometry
of representation spaces gives such a map. -/
structure Levi (R : RootBasis V I J) (S : RootBasis W I' J') where
  p : J → ℝ
  positive : ∀ i, 0 ≤ p i
  additive : R.Weight p
  e : J' ↪ J
  inside : ∀ i, p i = 0 ↔ i ∈ Set.range e
  L : One m →ₗ[ℂ] One d
  injective : Function.Injective L
  product : ∀ X Y, L (X * Y) = L X * L Y
  raise : ∀ i X, L (S.E i * X) = R.E (e i) * L X
  lower : ∀ i X, L (S.F i * X) = R.F (e i) * L X
  extendH : ∀ v, ∃ u, (∀ i, R.values u (e i) = S.values v i) ∧
    ∀ X, L (S.linearH v * X) = R.linearH u * L X

namespace Levi

variable (D : Levi R S)

lemma height_inside (i : J') : D.p (D.e i) = 0 := (D.inside _).mpr ⟨i,rfl⟩

def killed : Submodule ℂ (One m) where
  carrier := {X | ∀ i, 0 < D.p i → R.E i * D.L X = 0}
  zero_mem' := by simp
  add_mem' := fun {X Y} hx hy i hi => by rw [map_add,mul_add,hx i hi,hy i hi,zero_add]
  smul_mem' := fun z _ hx i hi => by rw [map_smul,mul_smul_comm,hx i hi,smul_zero]

lemma killed_apply {X : One m} (hx : X ∈ D.killed) {A : One d} {Y : One m}
    (hy : D.L Y = A * D.L X)
    (h : ∀ i, 0 < D.p i → adM (R.E i) A * D.L X = 0) : Y ∈ D.killed := by
  intro i hi
  have he := h i hi
  rw [ad_apply,sub_mul,mul_assoc,mul_assoc,hx i hi,mul_zero,sub_zero] at he
  rw [hy,he]

lemma killed_H (a : I') (X : One m) (hx : X ∈ D.killed) : S.H a * X ∈ D.killed := by
  classical
  obtain ⟨u,_,hu⟩ := D.extendH (Pi.single a 1)
  rw [← S.linearH_single a]
  refine D.killed_apply hx (hu X) fun i hi => ?_
  rw [ad_skew,R.linearH_eig,neg_mul,smul_mul_assoc,hx i hi,smul_zero,neg_zero]

lemma killed_E (j : J') (X : One m) (hx : X ∈ D.killed) : S.E j * X ∈ D.killed := by
  refine D.killed_apply hx (D.raise j X) fun i hi => ?_
  rw [R.raise,Finset.sum_mul]
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases h : R.N i (D.e j) k = 0
  · rw [h,Complex.ofReal_zero,zero_smul,zero_mul]
  have hk := D.additive i (D.e j) k h
  rw [smul_mul_assoc,hx k (by linarith [D.height_inside j]),smul_zero]

lemma killed_F (j : J') (X : One m) (hx : X ∈ D.killed) : S.F j * X ∈ D.killed := by
  refine D.killed_apply hx (D.lower j X) fun i hi => ?_
  have hji : D.e j ≠ i := by
    intro he
    rw [← he,D.height_inside] at hi
    exact lt_irrefl _ hi
  rw [ad_skew,RootBrackets.F,R.mixed _ _ hji,neg_mul,Finset.sum_mul,neg_eq_zero]
  refine Finset.sum_eq_zero fun k _ => ?_
  have hz : R.N i k (D.e j) = 0 := by
    by_contra h
    linarith [D.additive i k _ h,D.positive k,D.height_inside j]
  rw [hz,Complex.ofReal_zero,zero_smul,add_zero]
  by_cases h : R.N (D.e j) k i = 0
  · rw [h,Complex.ofReal_zero,zero_smul,zero_mul]
  have hk := D.additive (D.e j) k i h
  rw [smul_mul_assoc,hx k (by linarith [D.height_inside j]),smul_zero]

theorem killed_top (hW : W.cT ≠ 0) {v : One m} (hv : v ≠ 0)
    (ht : ∀ i, 0 < D.p i → R.E i * D.L v = 0) :
    D.killed = ⊤ := by
  refine S.root_stable_top hW D.killed_H D.killed_E D.killed_F ?_ ht hv
  intro B X hx i hi
  rw [D.product,← mul_assoc,hx i hi,zero_mul]

theorem restrict_K (h : D.killed = ⊤) {u : I → ℝ} {v : I' → ℝ}
    (hu : ∀ i, R.values u (D.e i) = S.values v i) (X : One m) :
    D.L (S.K (S.values v) * X) = R.K (R.values u) * D.L X := by
  have hx : X ∈ D.killed := by rw [h]; exact Submodule.mem_top
  simp only [RootBrackets.K, RootBrackets.weighted, Finset.sum_mul, smul_mul_assoc,
    map_sum, map_smul]
  refine Fintype.sum_of_injective D.e D.e.injective _ _ ?_ ?_
  · intro i hi
    have hp : 0 < D.p i := lt_of_le_of_ne (D.positive i) (fun e => hi ((D.inside i).mp e.symm))
    rw [RootBrackets.block,mul_assoc,hx i hp,mul_zero,smul_zero]
  · intro i
    rw [hu,RootBrackets.block,RootBrackets.block,mul_assoc,mul_assoc,D.lower,D.raise]

theorem commuting (hc : R.Commuting) (hW : W.cT ≠ 0) {v : One m} (hv : v ≠ 0)
    (ht : ∀ i, 0 < D.p i → R.E i * D.L v = 0) : S.Commuting := by
  intro a b
  have h := D.killed_top hW hv ht
  obtain ⟨u,hu,_⟩ := D.extendH a
  obtain ⟨w,hw,_⟩ := D.extendH b
  apply D.injective
  have ha := D.restrict_K h hu 1
  have hb := D.restrict_K h hw 1
  rw [mul_one] at ha hb
  rw [D.restrict_K h hu,D.restrict_K h hw,hb,ha,← mul_assoc,hc u w,mul_assoc]

/-- Every Levi subdiagram generated by a highest vector inherits
the weighted commutation identities from a passing ambient bond. -/
theorem of_test {h : Two d} (hi : Invariant V h) (hh : hᴴ = h) (hV : V.cT ≠ 0)
    {σ : ℝ} {y : Fin N → ℝ} (hy : y ≠ 0) (hσ : σ ≠ 0) (ht : Test V h σ (V.act y))
    (hW : W.cT ≠ 0) {v : One m} (hv : v ≠ 0) (hr : R.Highest (D.L v)) :
    S.Commuting :=
  D.commuting (R.commuting_root_operators hi hh hV hy hσ ht) hW hv
    (fun i _ => hr.annihilated i)

end Levi

end Kpz.Yangian
