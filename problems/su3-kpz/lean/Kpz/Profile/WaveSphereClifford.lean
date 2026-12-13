module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Data.Matrix.Block
public import Mathlib.Tactic.NoncommRing

/-!
# The spherical reflection as a matrix identity

A block construction realizes the real Euclidean space of every
dimension inside the Hermitian matrices. Its operator norm is exactly
the Euclidean norm. On a spherical square the reflection rule
preserves opposite edge lengths and gives two matrix identities.
-/

@[expose] public section

noncomputable section

open Real Matrix Filter Set
open scoped RealInnerProductSpace ComplexConjugate Topology Matrix.Norms.L2Operator

namespace Kpz.Profile.Sphere

abbrev Vec (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev Mat (ι : Type) := Matrix ι ι ℂ

/-- A Hermitian Clifford representation, including its finite index set. -/
structure Clifford (n : ℕ) where
  I : Type
  [fin : Fintype I]
  [dec : DecidableEq I]
  [ne : Nonempty I]
  G : Vec n →ₗ[ℝ] Mat I
  hermitian : ∀ u : Vec n, (G u)ᴴ = G u
  square : ∀ u : Vec n, G u * G u = ‖u‖^2 • (1 : Mat I)

attribute [instance] Clifford.fin Clifford.dec Clifford.ne

namespace Clifford

variable {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

def tail : Vec (n+1) →ₗ[ℝ] Vec n where
  toFun v := WithLp.toLp 2 (fun i => v i.succ)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma norm_tail (v : Vec (n+1)) :
    ‖v‖^2 = v 0 ^ 2 + ‖tail v‖^2 := by
  rw [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_succ,EuclideanSpace.real_norm_sq_eq]
  rfl

def double (G : Vec n →ₗ[ℝ] Mat ι) : Vec (n+1) →ₗ[ℝ] Mat (ι ⊕ ι) where
  toFun v := fromBlocks (v 0 • (1 : Mat ι)) (G (tail v)) (G (tail v)) (-(v 0 • (1 : Mat ι)))
  map_add' v w := by
    simp [fromBlocks_add,add_smul,add_comm]
  map_smul' c v := by
    simp [fromBlocks_smul,smul_smul]

private lemma double_square (a : ℝ) (M : Mat ι) (b : ℝ) (h : M*M = b • (1 : Mat ι)) :
    let N := fromBlocks (a • (1 : Mat ι)) M M (-(a • (1 : Mat ι)))
    N*N = (a^2 + b) • (1 : Mat (ι ⊕ ι)) := by
  intro N
  rw [show (1 : Mat (ι ⊕ ι)) = fromBlocks 1 0 0 1 from fromBlocks_one.symm,
    fromBlocks_smul]
  simp [N,fromBlocks_multiply,h,
    smul_smul,add_smul,sq,add_comm]

def beginRep : Clifford 0 where
  I := Unit
  G := 0
  hermitian _ := by simp
  square u := by simp [EuclideanSpace.real_norm_sq_eq]

def extend (R : Clifford n) : Clifford (n+1) where
  I := R.I ⊕ R.I
  G := double R.G
  hermitian u := by
    simp [double,fromBlocks_conjTranspose,R.hermitian]
  square u := by
    rw [norm_tail]
    exact double_square (u 0) _ _ (R.square (tail u))

/-- Repeated doubling of real symmetric blocks. -/
def standard : (n : ℕ) → Clifford n
  | 0 => beginRep
  | n+1 => (standard n).extend

variable (R : Clifford n)

lemma anticommutator (u v : Vec n) :
    R.G u * R.G v + R.G v * R.G u = (2 * ⟪u,v⟫) • (1 : Mat R.I) := by
  have h := R.square (u+v)
  rw [map_add,norm_add_sq_real,mul_add,add_mul,add_mul,R.square,R.square,
    add_smul,add_smul] at h
  exact add_left_cancel (a := ‖u‖^2 • (1 : Mat R.I)) (add_right_cancel
    (b := ‖v‖^2 • (1 : Mat R.I)) (by rw [← h]; abel))

lemma G_norm (u : Vec n) : ‖R.G u‖ = ‖u‖ := by
  have he := CStarRing.norm_star_mul_self (x := R.G u)
  rw [Matrix.star_eq_conjTranspose,R.hermitian,R.square,norm_smul,norm_one,mul_one,
    Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),← sq] at he
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp he.symm

lemma isometry : Isometry R.G := by
  refine Isometry.of_dist_eq fun u v => ?_
  rw [dist_eq_norm,dist_eq_norm,← map_sub,R.G_norm]

lemma unit (u : Vec n) (hu : ‖u‖ = 1) : R.G u * R.G u = 1 := by
  rw [R.square,hu,one_pow,one_smul]

end Clifford

variable {n : ℕ} {u v w : Vec n}

/-- The formula also covers opposite incoming values. Division by zero in
the scalar coefficient leaves `-u` in that case. -/
def reflect (u v w : Vec n) := (2 * ⟪v+w,u⟫ / ‖v+w‖^2) • (v+w) - u

lemma reflect_antipodal (u : Vec n) (h : v+w = 0) : reflect u v w = -u := by
  simp [reflect,h]

lemma reflect_norm (u v w : Vec n) : ‖reflect u v w‖ = ‖u‖ := by
  by_cases h : v+w = 0
  · rw [reflect_antipodal u h,norm_neg]
  have hp := norm_pos_iff.mpr h
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [reflect,norm_sub_sq_real,norm_smul,real_inner_smul_left,Real.norm_eq_abs,
    mul_pow,sq_abs]
  field_simp
  ring

lemma reflect_dot (u : Vec n) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) :
    ⟪v,reflect u v w⟫ = ⟪u,w⟫ ∧ ⟪w,reflect u v w⟫ = ⟪u,v⟫ := by
  by_cases h : v+w = 0
  · have he : w = -v := eq_neg_of_add_eq_zero_left (by rw [add_comm,h])
    rw [reflect_antipodal u h,he]
    simp [real_inner_comm]
  have hp := norm_pos_iff.mpr h
  have he : ‖v+w‖^2 = 2*⟪v,v+w⟫ := by
    rw [norm_add_sq_real,inner_add_right,real_inner_self_eq_norm_sq,hv,hw]
    ring
  have he' : ‖v+w‖^2 = 2*⟪w,v+w⟫ := by
    rw [norm_add_sq_real,inner_add_right,real_inner_self_eq_norm_sq,hv,hw,real_inner_comm w v]
    ring
  rw [reflect,inner_sub_right,inner_sub_right,real_inner_smul_right,real_inner_smul_right,
    inner_add_left,real_inner_comm v u,real_inner_comm w u]
  constructor
  · field_simp
    rw [he]
    ring
  field_simp
  rw [he']
  ring

lemma reflect_edges (u : Vec n) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) :
    dist v (reflect u v w) = dist u w ∧ dist w (reflect u v w) = dist u v := by
  obtain ⟨h₁,h₂⟩ := reflect_dot u hv hw
  constructor <;> apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp <;>
    simp only [dist_eq_norm,norm_sub_sq_real,reflect_norm,h₁,h₂,hv,hw,hu]

namespace Clifford

variable (R : Clifford n)

def edge (u v : Vec n) := R.G v * R.G u

lemma edge_adjoint (u v : Vec n) : (R.edge u v)ᴴ = R.edge v u := by
  simp [edge,conjTranspose_mul,R.hermitian]

lemma edge_chain (u : Vec n) (hv : ‖v‖ = 1) (w : Vec n) :
    R.edge v w * R.edge u v = R.edge u w := by
  rw [edge,edge,edge,mul_assoc,← mul_assoc (R.G v),R.unit v hv,one_mul]

lemma edge_inverse (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    R.edge v u * R.edge u v = 1 := by
  rw [R.edge_chain u hv,edge,R.unit u hu]

lemma edge_sum (u v : Vec n) :
    R.edge u v + R.edge v u = (2*⟪u,v⟫) • (1 : Mat R.I) := by
  rw [edge,edge,add_comm,R.anticommutator]

lemma edge_trace (u v : Vec n) :
    trace (R.edge u v) = (⟪u,v⟫:ℂ) * Fintype.card R.I := by
  have h := congrArg trace (R.edge_sum u v)
  rw [trace_add,edge,edge,trace_mul_comm (R.G u),trace_smul,trace_one,Complex.real_smul,
    Complex.ofReal_mul,Complex.ofReal_ofNat] at h
  rw [edge]
  linear_combination h / 2

lemma reflected_matrix (u v w : Vec n) :
    R.G (reflect u v w) * R.G (v+w) = R.G (v+w) * R.G u := by
  by_cases h : v+w = 0
  · simp [h]
  rw [reflect,map_sub,map_smul,sub_mul,Matrix.smul_mul,R.square,smul_smul,
    div_mul_cancel₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr h)),← R.anticommutator]
  abel

lemma square_sum (u v w : Vec n) :
    R.edge u v + R.edge u w =
      R.edge w (reflect u v w) + R.edge v (reflect u v w) := by
  have he := R.reflected_matrix u v w
  rw [map_add,mul_add,add_mul] at he
  rw [edge,edge,edge,edge,← he,add_comm]

lemma square_product (u : Vec n) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) :
    R.edge v (reflect u v w) * R.edge u v =
      R.edge w (reflect u v w) * R.edge u w := by
  rw [R.edge_chain u hv,R.edge_chain u hw]

end Clifford

end Kpz.Profile.Sphere
