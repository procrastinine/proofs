import Kpz.YangianCorrected.StringModel
import Kpz.YangianCorrected.RotorWindow

/-!
# Strings cover a unitary window

A window with a compatible adjoint is covered by the images of finitely many
strings of doublets. The maps commute with the spin and with the level-one
vector, and there are right inverses that commute with the spin.
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.Yangian Kpz.ThermalVertex
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder
namespace Kpz.Yangian.Corrected
open Fundamental Symmetric Axis Strings
attribute [local instance 100] LieRing.ofAssociativeRing

variable {ω : Type} [Fintype ω] [DecidableEq ω]

/-- A string that maps to a window. -/
structure Piece (S J : Triple (Mat ω)) where
  n : ℕ
  l : Sites (Fin n)
  nodup : (l.map Prod.fst).Nodup
  full : ∀ i, i ∈ l.map Prod.fst
  q : Matrix ω (Fin n → Fin 2) ℂ
  spin : ∀ a, S a*q = q*spins l a
  level : ∀ a, J a*q = q*levels l a

theorem spins_whole {κ : Type} [Fintype κ] [DecidableEq κ] (l : Sites κ) (hl : (l.map Prod.fst).Nodup)
    (hf : ∀ i, i ∈ l.map Prod.fst) (a : Axis) : spins l a = Spin.whole κ (T a : Block ℂ) := by
  have h : spins l a = ((l.map Prod.fst).map fun i => Spin.site i (T a : Block ℂ)).sum := by
    clear hl hf
    induction l with
    | nil => rfl
    | cons e l ih =>
      rw [List.map_cons,List.map_cons,List.sum_cons,← ih]
      rfl
  rw [h,Spin.whole,← List.sum_toFinset _ hl]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext i
  simp [hf i]

theorem spins_star {κ : Type} [Fintype κ] [DecidableEq κ] (l : Sites κ) (a : Axis) :
    (spins l (opp a))ᴴ = spins l a := by
  induction l with
  | nil => exact conjTranspose_zero
  | cons e l ih =>
    have h : (spinAt e.1 (opp a))ᴴ = spinAt e.1 a := by
      have h₁ := (map_star (Strings.place e.1) (T (opp a) : Block ℂ)).symm
      have h₂ : star (T (opp a) : Block ℂ) = T a := by
        ext i j
        rw [star_eq_conjTranspose,conjTranspose_apply]
        cases a <;> fin_cases i <;> fin_cases j <;> simp [T,opp]
      rw [h₂] at h₁
      exact h₁
    change (spinAt e.1 (opp a)+spins l (opp a))ᴴ = spinAt e.1 a+spins l a
    rw [conjTranspose_add,h,ih]

variable {S J : Triple (Mat ω)}

/-- The window as a module. -/
def windowModule (h : Level S J) : LevelModule where
  V := ω → ℂ
  S := Matrix.toLinAlgEquiv' ∘ S
  J := Matrix.toLinAlgEquiv' ∘ J
  level := h.map (Matrix.toLinAlgEquiv' (R:=ℂ) (n:=ω)).toAlgHom

/-- The vectors that are orthogonal to the image of a string. -/
def Piece.kernel (P : Piece S J) : Submodule ℂ (ω → ℂ) := LinearMap.ker (Matrix.mulVecLin P.qᴴ)

/-- Every list of rapidities is the list of a string. -/
theorem exists_sites (l' : List (Bool × ℂ)) : ∃ (n : ℕ) (l : Sites (Fin n)), (l.map Prod.fst).Nodup ∧
    (∀ i, i ∈ l.map Prod.fst) ∧ l.map Prod.snd = l' := by
  refine ⟨l'.length,List.ofFn fun i => (i,l'.get i),?_,?_,?_⟩
  · rw [List.map_ofFn]
    exact List.nodup_ofFn.mpr fun i j h => h
  · intro i
    rw [List.map_ofFn,List.mem_ofFn]
    exact ⟨i,rfl⟩
  · rw [List.map_ofFn]
    exact List.ofFn_get l'

/-- A homomorphism from an abstract product gives a string that maps to the window. -/
theorem exists_piece (h : Level S J) {n : ℕ} (l : Sites (Fin n)) (hl : (l.map Prod.fst).Nodup)
    (hf : ∀ i, i ∈ l.map Prod.fst) (g : LevelModule.Hom (LevelModule.string (l.map Prod.snd)) (windowModule h)) :
    ∃ P : Piece S J, ∀ w, ∃ y, P.q *ᵥ y = g.map w := by
  let t : ((Fin n → Fin 2) → ℂ) →ₗ[ℂ] (ω → ℂ) := g.map ∘ₗ read l
  have ht (x) : LinearMap.toMatrix' t *ᵥ x = t x := by
    rw [← Matrix.toLin'_apply,Matrix.toLin'_toMatrix']
  have hs (a : Axis) (x) : S a *ᵥ t x = t (spins l a *ᵥ x) := by
    change _ = g.map (read l _)
    rw [(read_models hl a).1,g.spin]
    rfl
  have hj (a : Axis) (x) : J a *ᵥ t x = t (levels l a *ᵥ x) := by
    change _ = g.map (read l _)
    rw [(read_models hl a).2,g.level]
    rfl
  refine ⟨⟨n,l,hl,hf,LinearMap.toMatrix' t,fun a => ?_,fun a => ?_⟩,fun w => ?_⟩
  · refine Matrix.ext_of_mulVec_single fun i => ?_
    rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,ht,ht,hs]
  · refine Matrix.ext_of_mulVec_single fun i => ?_
    rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,ht,ht,hj]
  · obtain ⟨x,hx⟩ := read_surjective hl w
    exact ⟨x,(ht x).trans (congrArg g.map hx)⟩

/-- No vector is orthogonal to the images of all strings. -/
theorem kernels_trivial (h : Level S J) (hc : Compact S J) : ⨅ P : Piece S J, P.kernel = ⊥ := by
  let E := windowModule h
  let K : Submodule ℂ (ω → ℂ) := ⨅ P : Piece S J, P.kernel
  have hK (v : ω → ℂ) : v ∈ K ↔ ∀ P : Piece S J, P.qᴴ *ᵥ v = 0 := Submodule.mem_iInf _
  have hs (P : Piece S J) (a : Axis) : P.qᴴ*S a = (spins P.l (opp a))ᴴ*P.qᴴ := by
    have h₁ : (S (opp a))ᴴ = S a := by
      have := hc.zero (opp a)
      rwa [opp_inv] at this
    rw [← h₁,← conjTranspose_mul,P.spin,conjTranspose_mul]
  have hj (P : Piece S J) (a : Axis) : P.qᴴ*J a = -((levels P.l (opp a))ᴴ*P.qᴴ) := by
    have h₁ : (J (opp a))ᴴ = -J a := by
      have := hc.one (opp a)
      rwa [opp_inv] at this
    rw [← conjTranspose_mul,← P.level,conjTranspose_mul,h₁,Matrix.mul_neg,neg_neg]
  have hKs (a : Axis) (v : ω → ℂ) (hv : v ∈ K) : S a *ᵥ v ∈ K := (hK _).mpr fun P => by
    rw [Matrix.mulVec_mulVec,hs,← Matrix.mulVec_mulVec,(hK v).mp hv P,Matrix.mulVec_zero]
  have hKj (a : Axis) (v : ω → ℂ) (hv : v ∈ K) : J a *ᵥ v ∈ K := (hK _).mpr fun P => by
    rw [Matrix.mulVec_mulVec,hj,Matrix.neg_mulVec,← Matrix.mulVec_mulVec,(hK v).mp hv P,Matrix.mulVec_zero,neg_zero]
  have hS : E.Stable K := ⟨hKs,hKj⟩
  by_contra h₀
  obtain ⟨U,hU,hUK,hi⟩ := LevelModule.exists_irreducible hS h₀
  obtain ⟨l',g,hg⟩ := hi.exists_string
  obtain ⟨n,l,hl,hf,rfl⟩ := exists_sites l'
  obtain ⟨P,hP⟩ := exists_piece h l hl hf ((LevelModule.inclusion hU).comp g)
  haveI := hi.nontrivial
  obtain ⟨y,hy⟩ := exists_ne (0 : (LevelModule.sub hU).V)
  obtain ⟨w,hw⟩ := hg y
  obtain ⟨x,hx⟩ := hP w
  let v : ω → ℂ := (show U from y).1
  have hv : P.q *ᵥ x = v := by
    rw [hx]
    change (LevelModule.inclusion hU).map (g.map w) = v
    rw [hw]
    rfl
  have h₁ : P.qᴴ *ᵥ v = 0 := (hK v).mp (hUK (show U from y).2) P
  have h₂ : star v ⬝ᵥ v = 0 := by
    nth_rewrite 1 [← hv]
    rw [Matrix.star_mulVec,← Matrix.dotProduct_mulVec,h₁,dotProduct_zero]
  exact hy (Subtype.ext (dotProduct_star_self_eq_zero.mp h₂))

theorem exists_pieces (h : Level S J) (hc : Compact S J) : ∃ t : Finset (Piece S J),
    ∀ v : ω → ℂ, (∀ P ∈ t, P.qᴴ *ᵥ v = 0) → v = 0 := by
  obtain ⟨t,ht⟩ := Finset.exists_inf_le (fun P : Piece S J => P.kernel)
  refine ⟨t,fun v hv => ?_⟩
  have h₁ : v ∈ t.inf fun P : Piece S J => P.kernel := by
    rw [Finset.inf_eq_iInf,Submodule.mem_iInf]
    intro P
    rw [Submodule.mem_iInf]
    exact fun hP => hv P hP
  have h₂ : v ∈ ⨅ P : Piece S J, P.kernel := (Submodule.mem_iInf _).mpr fun P => ht P h₁
  rw [kernels_trivial h hc] at h₂
  exact h₂

/-- The atlas of a window whose charts are strings. -/
theorem exists_atlas (h : Level S J) (hc : Compact S J) : ∃ A : Spin.Atlas S,
    ∀ e, ∃ l : Sites (A.chart e).κ, (l.map Prod.fst).Nodup ∧ (∀ i, i ∈ l.map Prod.fst) ∧
      (∀ a, S a*(A.chart e).q = (A.chart e).q*spins l a) ∧ ∀ a, J a*(A.chart e).q = (A.chart e).q*levels l a := by
  obtain ⟨t,ht⟩ := exists_pieces h hc
  let Q : Mat ω := ∑ P : t, P.1.q*P.1.qᴴ
  have hs (P : Piece S J) (a : Axis) : P.qᴴ*S a = spins P.l a*P.qᴴ := by
    have h₁ : (S (opp a))ᴴ = S a := by
      have := hc.zero (opp a)
      rwa [opp_inv] at this
    rw [← h₁,← conjTranspose_mul,P.spin,conjTranspose_mul,spins_star]
  have hQ (a : Axis) : S a*Q = Q*S a := by
    simp only [Q,Matrix.mul_sum,Matrix.sum_mul]
    refine Finset.sum_congr rfl fun P _ => ?_
    rw [← Matrix.mul_assoc,P.1.spin,Matrix.mul_assoc,Matrix.mul_assoc,hs]
  have hinj : Function.Injective (Matrix.mulVec Q) := by
    intro v w hvw
    refine sub_eq_zero.mp (ht _ fun P hP => ?_)
    have h₁ : Q *ᵥ (v-w) = 0 := by rw [Matrix.mulVec_sub]; exact sub_eq_zero.mpr hvw
    have h₂ : ∑ P : t, star (P.1.qᴴ *ᵥ (v-w)) ⬝ᵥ (P.1.qᴴ *ᵥ (v-w)) = 0 := by
      have h₃ : star (v-w) ⬝ᵥ (Q *ᵥ (v-w)) = 0 := by rw [h₁,dotProduct_zero]
      rw [← h₃]
      simp only [Q,Matrix.sum_mulVec,dotProduct_sum]
      refine Finset.sum_congr rfl fun P _ => ?_
      rw [Matrix.star_mulVec,conjTranspose_conjTranspose,← Matrix.dotProduct_mulVec,Matrix.mulVec_mulVec]
    have h₄ := (Finset.sum_eq_zero_iff_of_nonneg fun (P : t) _ => dotProduct_star_self_nonneg (P.1.qᴴ *ᵥ (v-w))).mp h₂
    have h₅ : star (P.qᴴ *ᵥ (v-w)) ⬝ᵥ (P.qᴴ *ᵥ (v-w)) = 0 := h₄ ⟨P,hP⟩ (mem_univ _)
    exact dotProduct_star_self_eq_zero.mp h₅
  have hu : IsUnit Q := Matrix.mulVec_injective_iff_isUnit.mp hinj
  have hd : IsUnit Q.det := (Matrix.isUnit_iff_isUnit_det Q).mp hu
  have hi (a : Axis) : Q⁻¹*S a = S a*Q⁻¹ := by
    calc _ = Q⁻¹*(S a*Q)*Q⁻¹ := by rw [Matrix.mul_assoc,Matrix.mul_assoc,Matrix.mul_nonsing_inv _ hd,Matrix.mul_one]
      _ = _ := by rw [hQ,← Matrix.mul_assoc,Matrix.nonsing_inv_mul _ hd,Matrix.one_mul]
  let A : Spin.Atlas S := {
    E := t
    chart := fun P => {
      κ := Fin P.1.n
      q := P.1.q
      p := P.1.qᴴ*Q⁻¹
      source := fun a => by rw [P.1.spin,spins_whole _ P.1.nodup P.1.full]
      target := fun a => by
        rw [← spins_whole _ P.1.nodup P.1.full,← Matrix.mul_assoc,← hs,Matrix.mul_assoc,← hi,Matrix.mul_assoc] }
    covers := by
      simp only [← Matrix.mul_assoc]
      rw [← Matrix.sum_mul]
      exact Matrix.mul_nonsing_inv _ hd }
  exact ⟨A,fun P => ⟨P.1.l,P.1.nodup,P.1.full,P.1.spin,P.1.level⟩⟩

end Kpz.Yangian.Corrected
