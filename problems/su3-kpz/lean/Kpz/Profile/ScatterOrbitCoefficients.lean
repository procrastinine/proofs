import Kpz.Profile.ScatterCommonOrbit

/-!
# The two coefficients determine a cyclic tensor product

When the factors have distinct squared radii, their Hermitian sum is
invertible. Stability under the two coefficients then implies stability
under each factor. In a common orbit the radii also determine how the
adjoint of each coefficient acts on both coordinates.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix Finset Kpz.Lax
open scoped ComplexOrder

namespace Kpz.Profile.Scatter

variable {ι κ d : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype d] [LinearOrder d]
  {X Y : Matrix d d (Matrix ι ι ℂ)} {a b : ℂ}

lemma unequal_square_unit (hx : Xᴴ = X) (hy : Yᴴ = Y)
    (hxx : X * X = a • 1) (hyy : Y * Y = b • 1) (hab : a ≠ b) :
    IsUnit (X + Y) := by
  rw [← MulEquiv.isUnit_map flatten, map_add]
  let A := flatten X
  let B := flatten Y
  have ha : Aᴴ * A = a • 1 := by
    unfold A
    rw [flatten_adjoint, hx, ← map_mul, hxx, map_smul, map_one]
  have hb : Bᴴ * B = b • 1 := by
    unfold B
    rw [flatten_adjoint, hy, ← map_mul, hyy, map_smul, map_one]
  have hi : Function.Injective (LinearMap.mulLeft ℂ (A + B)) := by
    intro M N h
    let D := M - N
    have he : A * D = -(B * D) := by
      rw [← add_eq_zero_iff_eq_neg, ← Matrix.add_mul]
      change (A + B) * (M - N) = 0
      rw [Matrix.mul_sub, sub_eq_zero]
      exact h
    have ht := congrArg (fun Z => Zᴴ * Z) he
    simp only [conjTranspose_mul, conjTranspose_neg, neg_mul_neg, Matrix.mul_assoc] at ht
    rw [← Matrix.mul_assoc Aᴴ, ← Matrix.mul_assoc Bᴴ, ha, hb] at ht
    simp only [Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul] at ht
    have hd : Dᴴ * D = 0 := by
      exact (smul_eq_zero.mp (show (a - b) • (Dᴴ * D) = 0 by rw [sub_smul, sub_eq_zero, ht])).resolve_left
        (sub_ne_zero.mpr hab)
    exact sub_eq_zero.mp (Matrix.conjTranspose_mul_self_eq_zero.mp hd)
  obtain ⟨V, hv⟩ := LinearMap.injective_iff_surjective.mp hi 1
  exact IsUnit.of_mul_eq_one V hv

lemma stable_both {K : Submodule ℂ (ι → ℂ)} (hu : IsUnit (X + Y))
    (hyy : Y * Y = b • 1) (hs : Stable K (X + Y)) (hc : Stable K (X * Y)) :
    Stable K X ∧ Stable K Y := by
  have hy : Stable K Y := by
    apply Stable.cancel hs hu
    rw [Matrix.add_mul, hyy]
    exact hc.add (Stable.one.smul b)
  have hx := hs.sub hy
  rw [add_sub_cancel_right] at hx
  exact ⟨hx,hy⟩

namespace Pencil

variable {P : Pencil d (Matrix ι ι ℂ)} {Q : Pencil d (Matrix κ κ ℂ)}
  {x : ι → ℂ} {y : κ → ℂ} {c : ℂ}

structure AdjointLaw (P : Pencil d (Matrix ι ι ℂ)) (c : ℂ) : Prop where
  linear : P.Sᴴ = P.S
  constant : P.Cᴴ = P.S * P.S - c • 1 - P.C

lemma adjointLaw (hx : Xᴴ = X) (hy : Yᴴ = Y)
    (hxx : X * X = a • 1) (hyy : Y * Y = b • 1) :
    (pencil X Y).AdjointLaw (a + b) := by
  constructor
  · exact (conjTranspose_add X Y).trans (by rw [hx,hy]; rfl)
  simpa [shiftSpin, pencil] using adjoint_product hx hy hxx hyy 0

lemma common_linear (i j : d) {p : (ι → ℂ) × (κ → ℂ)}
    (hp : p ∈ P.commonOrbit Q x y) :
    (P.S i j *ᵥ p.1, Q.S i j *ᵥ p.2) ∈ P.commonOrbit Q x y :=
  common_step ⟨.linear,i,j⟩ hp

lemma common_constant (i j : d) {p : (ι → ℂ) × (κ → ℂ)}
    (hp : p ∈ P.commonOrbit Q x y) :
    (P.C i j *ᵥ p.1, Q.C i j *ᵥ p.2) ∈ P.commonOrbit Q x y :=
  common_step ⟨.constant,i,j⟩ hp

lemma common_adjoint (ha : P.AdjointLaw c) (hb : Q.AdjointLaw c) :
    P.ClosedAdjoints Q x y := by
  rintro ⟨m,i,j⟩ p hp
  let W := P.commonOrbit Q x y
  cases m
  · change (P.Sᴴ j i *ᵥ p.1, Q.Sᴴ j i *ᵥ p.2) ∈ W
    rw [ha.linear, hb.linear]
    exact common_linear j i hp
  change (P.Cᴴ j i *ᵥ p.1, Q.Cᴴ j i *ᵥ p.2) ∈ W
  have h₁ : ((P.S * P.S) j i *ᵥ p.1, (Q.S * Q.S) j i *ᵥ p.2) ∈ W := by
    rw [Matrix.mul_apply, Matrix.mul_apply, sum_mulVec, sum_mulVec]
    have he := W.sum_mem (t := univ) fun k _ => common_linear j k (common_linear k i hp)
    convert he using 1
    ext <;> simp [Prod.fst_sum, Prod.snd_sum, ← mulVec_mulVec]
  have h₂ : ((c • (1 : Matrix d d (Matrix ι ι ℂ))) j i *ᵥ p.1,
      (c • (1 : Matrix d d (Matrix κ κ ℂ))) j i *ᵥ p.2) ∈ W := by
    by_cases hij : j = i
    · subst j
      simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_mulVec, one_mulVec]
      exact W.smul_mem c hp
    simp [Matrix.one_apply_ne hij]
    exact W.zero_mem
  rw [ha.constant, hb.constant]
  simp only [Matrix.sub_apply, sub_mulVec]
  exact W.sub_mem (W.sub_mem h₁ h₂) (common_constant j i hp)

set_option maxHeartbeats 600000 in
lemma common_full (Q : Pencil d (Matrix κ κ ℂ)) (y : κ → ℂ)
    (hu : IsUnit (X + Y)) (hyy : Y * Y = b • 1) (hj : JointCyclic X Y x) :
    ∀ v, ∃ w, (v,w) ∈ (pencil X Y).commonOrbit Q x y := by
  let R := (pencil X Y).commonOrbit Q x y
  let K := R.map (LinearMap.fst ℂ (ι → ℂ) (κ → ℂ))
  have he (v : ι → ℂ) : v ∈ K ↔ ∃ w, (v,w) ∈ R := by
    constructor
    · rintro ⟨⟨z,w⟩,hw,h⟩
      change z = v at h
      exact ⟨w,h ▸ hw⟩
    rintro ⟨w,hw⟩
    exact ⟨(v,w),hw,rfl⟩
  have hs : Stable K (X + Y) := by
    intro i j v hv
    obtain ⟨w,hw⟩ := (he v).mp hv
    exact (he _).mpr ⟨_,common_linear (P := pencil X Y) (Q := Q) (p := (v,w)) i j hw⟩
  have hc : Stable K (X * Y) := by
    intro i j v hv
    obtain ⟨w,hw⟩ := (he v).mp hv
    exact (he _).mpr ⟨_,common_constant (P := pencil X Y) (Q := Q) (p := (v,w)) i j hw⟩
  obtain ⟨hx,hy⟩ := stable_both hu hyy hs hc
  exact fun v => (he _).mp (hj K ((he _).mpr ⟨y,common_seed (pencil X Y) Q x y⟩) hx hy v)

end Pencil

end Kpz.Profile.Scatter
