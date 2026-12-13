module

public import Kpz.Profile.WaveSchurBasis

/-!
# The scalar Schur equation from the moving shift

In the upper right block of the commutator the within-family rotation
does not change a diagonal entry. Only a single edge of the weighted
shift contributes to its derivative. Index zero denotes the coefficient
at the boundary, so the first moving coefficient has index one.
-/

@[expose] public section

noncomputable section

open Filter Set Matrix
open scoped Topology

namespace Kpz.Profile.Schur

open scoped InnerProductSpace

variable {G H : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

local instance realInner (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℂ V] :
    InnerProductSpace ℝ V := InnerProductSpace.rclikeToReal ℂ V

private lemma adjoint_real (A : Op G) (x y : G) : ⟪x,A y⟫_ℝ = ⟪star A x,y⟫_ℝ := by
  rw [real_inner_eq_re_inner ℂ, real_inner_eq_re_inner ℂ, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_left]

private lemma mixed_star {U B C : Op G} (hb : IsSelfAdjoint B) (hc : IsSelfAdjoint C) :
    star (mixed U B C) = -mixed U B C := by
  have h := congrArg (fun M : Blocks (Op G) => M 1 0) (rotation_star (U := U) hb hc)
  simpa [rotation] using h

private lemma mixed_entry {U B C : Op G} {v w : G} {u b c : ℝ}
    (hw : ‖w‖ = 1) (hu : U v = u • w) (ho : ⟪U w,v⟫_ℝ = 0)
    (hc : IsSelfAdjoint C)
    (hbw : B w = b • w) (hcv : C v = c • v)
    (hbv : ∃ a : ℝ, B v = a • v) (hcw : ∃ a : ℝ, C w = a • w) :
    ⟪w,mixed U B C v⟫_ℝ = u * (b-c) / 2 := by
  obtain ⟨a, ha⟩ := hbv
  obtain ⟨d, hd⟩ := hcw
  have he : ⟪w,star U v⟫_ℝ = 0 := by rw [adjoint_real,star_star,ho]
  have hf : ⟪w,C (star U v)⟫_ℝ = 0 := by
    rw [adjoint_real,hc.star_eq,hd,real_inner_smul_left,he,mul_zero]
  simp only [mixed, smul_apply, mul_apply_eq_comp, _root_.sub_apply, _root_.add_apply,
    hu, ha, hcv, ContinuousLinearMap.map_smul_of_tower,hbw, real_inner_smul_right,
    inner_add_right,inner_sub_right,hf,he,real_inner_self_eq_norm_sq,hw]
  ring

private lemma entry_bracket {U B C : Op G} {v w : G} {u b c : ℝ}
    (hw : ‖w‖ = 1) (hu : U v = u • w) (hu' : star U w = u • v)
    (ho : ⟪U w,v⟫_ℝ = 0) (hb : IsSelfAdjoint B) (hc : IsSelfAdjoint C)
    (hbw : B w = b • w) (hcv : C v = c • v)
    (hbv : ∃ a : ℝ, B v = a • v) (hcw : ∃ a : ℝ, C w = a • w) :
    ⟪w,(bracket (shift U B C) (rotation U B C) 0 1) w⟫_ℝ = u^2 * (c-b) := by
  let A : Op G := (1/2:ℝ) • (star U * star U - U*U)
  let D := mixed U B C
  have hd : ⟪w,D v⟫_ℝ = u * (b-c)/2 := mixed_entry hw hu ho hc hbw hcv hbv hcw
  have hsk : star D = -D := mixed_star hb hc
  have h₁ : ⟪w,U (D w)⟫_ℝ = -u * (u * (b-c)/2) := by
    rw [adjoint_real,hu',real_inner_smul_left,adjoint_real,hsk,_root_.neg_apply,
      inner_neg_left, real_inner_comm,hd]
    ring
  obtain ⟨d, hcw'⟩ := hcw
  have h₂ : ⟪w,C (A w)⟫_ℝ = ⟪w,A (C w)⟫_ℝ := by
    rw [adjoint_real,hc.star_eq,hcw',ContinuousLinearMap.map_smul_of_tower,
      real_inner_smul_left,real_inner_smul_right]
  have he : bracket (shift U B C) (rotation U B C) 0 1 = U*D+C*A - (A*C+D*star U) := by
    simp [bracket,shift,rotation,A,D]
  rw [he,_root_.sub_apply,_root_.add_apply,_root_.add_apply,inner_sub_right,inner_add_right,
    inner_add_right,mul_apply_eq_comp,mul_apply_eq_comp,mul_apply_eq_comp,mul_apply_eq_comp,
    h₁,h₂,hu',ContinuousLinearMap.map_smul_of_tower,real_inner_smul_right,hd]
  ring

lemma Splitting.injective (e : Splitting G H) : Function.Injective e.block := by
  intro M N h
  ext i j v
  rw [← e.entry M i j v, h, e.entry]

lemma Splitting.unitary {e : Splitting G H} {M : Blocks (Op G)}
    (h : e.block M ∈ _root_.unitary (Op H)) : M ∈ _root_.unitary (Blocks (Op G)) := by
  rw [Unitary.mem_iff] at h ⊢
  exact ⟨e.injective (by simpa only [map_mul,map_star,map_one] using h.1),
    e.injective (by simpa only [map_mul,map_star,map_one] using h.2)⟩

/-- The shift and diagonal coefficients in the two summands of the moving basis.
    The vectors only need to be orthonormal for the entrywise conclusions. -/
structure Coordinates (G : Type*) [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    [CompleteSpace G] where
  v : ℕ → G
  ortho : Orthonormal ℂ v
  U : ℝ → Op G
  B : ℝ → Op G
  C : ℝ → Op G
  u : ℝ → ℕ → ℝ
  b : ℝ → ℕ → ℝ
  selfB : ∀ x, 0 ≤ x → IsSelfAdjoint (B x)
  selfC : ∀ x, 0 ≤ x → IsSelfAdjoint (C x)
  forward : ∀ x, 0 ≤ x → ∀ i, U x (v i) = u x i • v (i+1)
  backward : ∀ x, 0 ≤ x → ∀ i, star (U x) (v (i+1)) = u x i • v i
  first : ∀ x, 0 ≤ x → ∀ i, B x (v i) = b x (i+1) • v i
  second : ∀ x, 0 ≤ x → ∀ i, C x (v i) = b x i • v i

namespace Coordinates
variable (a : Coordinates G) {x : ℝ}

def matrix (t : ℝ) := shift (a.U t) (a.B t) (a.C t)
def generator (t : ℝ) := rotation (a.U t) (a.B t) (a.C t)

theorem normalized (hx : 0 ≤ x) (hz : a.matrix x ∈ unitary (Blocks (Op G))) (i : ℕ) :
    a.u x i ^ 2 = 1 - a.b x (i+1) ^ 2 := by
  have he : star (a.U x)*a.U x + a.B x*a.B x = 1 := by
    have h := congrArg (fun M : Blocks (Op G) => M 0 0) (Unitary.star_mul_self_of_mem hz)
    unfold matrix at h
    rw [shift_star (a.selfB x hx) (a.selfC x hx)] at h
    simpa [shift] using h
  have h := congrArg (fun T : Op G => ⟪a.v i,T (a.v i)⟫_ℝ) he
  simp only [_root_.add_apply,mul_apply_eq_comp,a.forward x hx, a.first x hx,
    ContinuousLinearMap.map_smul_of_tower,a.backward x hx,one_apply_eq_self,
    inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq,a.ortho.norm_eq_one] at h
  linarith

theorem bound (hx : 0 ≤ x) (hz : a.matrix x ∈ unitary (Blocks (Op G))) (i : ℕ) :
    |a.b x (i+1)| ≤ 1 := by
  rw [abs_le]
  constructor <;> nlinarith [a.normalized hx hz i, sq_nonneg (a.u x i)]

theorem strict (hx : 0 ≤ x) (hz : a.matrix x ∈ unitary (Blocks (Op G)))
    {i : ℕ} (hu : 0 < a.u x i) : |a.b x (i+1)| < 1 := by
  rw [abs_lt]
  constructor <;> nlinarith [a.normalized hx hz i, sq_pos_of_pos hu]

theorem bracket_value (hx : 0 ≤ x) (i : ℕ) :
    ⟪a.v (i+1),bracket (a.matrix x) (a.generator x) 0 1 (a.v (i+1))⟫_ℝ =
      a.u x i ^ 2 * (a.b x i - a.b x (i+2)) := by
  refine entry_bracket (a.ortho.norm_eq_one (i+1)) (a.forward x hx i)
    (a.backward x hx i) ?_ (a.selfB x hx) (a.selfC x hx)
    (a.first x hx (i+1)) (a.second x hx i)
    ⟨_,a.first x hx i⟩ ⟨_,a.second x hx (i+1)⟩
  rw [a.forward x hx (i+1),real_inner_smul_left,real_inner_eq_re_inner ℂ,
    a.ortho.inner_eq_zero (by omega)]
  simp

variable {W : ℝ → Op H} {Z : Op H} (e : Splitting G H)
  (hw : ∀ t, 0 ≤ t → W t ∈ unitary (Op H))
  (hz : ∀ t, 0 ≤ t → star (W t) * Z * W t = e.block (a.matrix t))

include hw hz in
lemma unitary_matrix (hZ : Z ∈ unitary (Op H)) (hx : 0 ≤ x) :
    a.matrix x ∈ unitary (Blocks (Op G)) := by
  apply e.unitary
  rw [← hz x hx]
  exact mul_mem (mul_mem (Unitary.star_mem (hw x hx)) hZ) (hw x hx)

include hw hz in
theorem derivative [Nontrivial H] (hZ : Z ∈ unitary (Op H)) (hx : 0 ≤ x)
    (hd : StrongDeriv W (W x * e.block (a.generator x)) x) (i : ℕ) :
    HasDerivWithinAt (fun t => a.b t (i+1))
      ((1 - a.b x (i+1)^2) * (a.b x i - a.b x (i+2))) (Ici 0) x := by
  have h := shift_deriv e.block hw hx (hz x hx) hd
  have h' := e.entry_deriv hz hx h 0 1 (a.v (i+1))
  have hd' := (innerSL ℝ (a.v (i+1))).hasFDerivAt.comp_hasDerivWithinAt x h'
  change HasDerivWithinAt (fun t => ⟪a.v (i+1),a.C t (a.v (i+1))⟫_ℝ)
    ⟪a.v (i+1),bracket (a.matrix x) (a.generator x) 0 1 (a.v (i+1))⟫_ℝ (Ici 0) x at hd'
  rw [a.bracket_value hx i, a.normalized hx (a.unitary_matrix e hw hz hZ hx) i] at hd'
  have he : ∀ t, 0 ≤ t → a.b t (i+1) = ⟪a.v (i+1),a.C t (a.v (i+1))⟫_ℝ := by
    intro t ht
    rw [a.second t ht (i+1),real_inner_smul_right,real_inner_self_eq_norm_sq,
      a.ortho.norm_eq_one,one_pow,mul_one]
  exact hd'.congr he (he x hx)

end Coordinates

end Kpz.Profile.Schur
