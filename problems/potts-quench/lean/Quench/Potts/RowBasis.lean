module

public import Quench.Potts.JointMatrices
public import Quench.Potts.RowLine

/-!
# A complete basis of physical eigenlines

Colour symmetry can be imposed at the same time as diagonalization of
the rows. Choose any single permutation of the colours. The physical
rows commute with that permutation and its inverse.
-/

@[expose] public section
noncomputable section

open Matrix
namespace Quench.Potts

variable {J C : Type*} [Fintype J] [DecidableEq J] [Fintype C] [DecidableEq C]

/-- Relabel every colour in a configuration by the same permutation. -/
def relabel (J : Type*) [Fintype J] [DecidableEq J] (e : Equiv.Perm C) :
    Matrix (J → C) (J → C) ℝ :=
  Matrix.of fun b a => if e ∘ a = b then 1 else 0

omit [Fintype C] [DecidableEq C] [Fintype J] [DecidableEq J] in
private theorem relabel_iff (e : Equiv.Perm C) (a b : J → C) :
    e ∘ a = b ↔ e.symm ∘ b = a := by
  constructor
  · rintro rfl
    funext i
    simp
  · rintro h
    subst a
    funext i
    simp

omit [Fintype C] in
theorem relabel_transpose (e : Equiv.Perm C) :
    (relabel J e)ᵀ = relabel J e.symm := by
  ext b a
  simp only [Matrix.transpose_apply, relabel, Matrix.of_apply, relabel_iff e]

theorem relabel_mul (e : Equiv.Perm C) (M : Matrix (J → C) (J → C) ℝ) (b a : J → C) :
    (relabel J e * M) b a = M (e.symm ∘ b) a := by
  simp [Matrix.mul_apply, relabel, relabel_iff e, ite_mul]

theorem mul_relabel (e : Equiv.Perm C) (M : Matrix (J → C) (J → C) ℝ) (b a : J → C) :
    (M * relabel J e) b a = M b (e ∘ a) := by
  simp [Matrix.mul_apply, relabel, mul_ite]

theorem relabel_inverse (e : Equiv.Perm C) :
    relabel J e * relabel J e.symm = 1 := by
  ext b a
  rw [relabel_mul, Matrix.one_apply]
  simp [relabel, Function.comp_def, eq_comm, funext_iff]

theorem relabel_commute (s : Equiv.Perm J) (e : Equiv.Perm C) (r : ℝ) :
    relabel J e * T s r = T s r * relabel J e := by
  ext b a
  rw [relabel_mul, mul_relabel]
  simp [T, row, δ, Equiv.eq_symm_apply]

def rowFamily (s : Equiv.Perm J) (e : Equiv.Perm C) :
    Option {r : ℝ // 0 < r} → Matrix (J → C) (J → C) ℝ
  | none => relabel J e
  | some r => T s r.val

theorem rowFamily_commute (s : Equiv.Perm J) (e : Equiv.Perm C)
    (p q : Option {r : ℝ // 0 < r}) :
    rowFamily s e p * rowFamily s e q = rowFamily s e q * rowFamily s e p := by
  cases p <;> cases q
  · rfl
  · exact relabel_commute s e _
  · exact (relabel_commute s e _).symm
  · rename_i r t
    exact T_commute s t.2.le r.2.le

theorem rowFamily_adjoint [Nonempty C] (s : Equiv.Perm J) (e : Equiv.Perm C)
    (p q : Option {r : ℝ // 0 < r}) :
    (rowFamily s e p)ᵀ * rowFamily s e q = rowFamily s e q * (rowFamily s e p)ᵀ := by
  cases p <;> cases q
  · rw [rowFamily, relabel_transpose, relabel_inverse]
    exact relabel_inverse e.symm
  · rw [rowFamily, rowFamily, relabel_transpose, relabel_commute]
  · rename_i r
    have h := congrArg Matrix.transpose (relabel_commute s e.symm r.val)
    simpa only [rowFamily, Matrix.transpose_mul, relabel_transpose,
      Equiv.symm_symm] using h
  · rename_i r t
    exact T_commute_transpose s r.2 t.2.le

private theorem map_commute {N : Type*} [Fintype N] {A B : Matrix N N ℝ} (h : A * B = B * A) :
    Commute (A.map Complex.ofReal) (B.map Complex.ofReal) := by
  change A.map Complex.ofRealHom * B.map Complex.ofRealHom =
    B.map Complex.ofRealHom * A.map Complex.ofRealHom
  rw [← Matrix.map_mul, ← Matrix.map_mul, h]

theorem row_basis [Nonempty C] (s : Equiv.Perm J) (e : Equiv.Perm C) :
    ∃ b : OrthonormalBasis (J → C) ℂ (EuclideanSpace ℂ (J → C)), ∀ k,
      ∃ L : RowLine C s, L.v = (b k).ofLp ∧
        (relabel J e).map Complex.ofReal *ᵥ L.v = L.value ((relabel J e).map Complex.ofReal) • L.v := by
  let M := fun i => (rowFamily s e i).map Complex.ofReal
  have hc (i j) : Commute (M i) (M j) := map_commute (rowFamily_commute s e i j)
  have ha (i j) : Commute (M i)ᴴ (M j) := by
    have he : (M i)ᴴ = (rowFamily s e i)ᵀ.map Complex.ofReal := by
      ext b a
      simp [M]
    rw [he]
    exact map_commute (rowFamily_adjoint s e i j)
  obtain ⟨b, hb⟩ := joint_basis M hc ha
  refine ⟨b, fun k => ?_⟩
  have hn : (b k).ofLp ≠ 0 := fun h =>
    b.orthonormal.ne_zero k (WithLp.ofLp_injective 2 h)
  let L : RowLine C s :=
    ⟨(b k).ofLp, hn, fun r hr => by
      rw [transfer_ofReal]
      exact hb k (some ⟨r, hr⟩)⟩
  obtain ⟨z, hz⟩ := hb k none
  refine ⟨L, rfl, ?_⟩
  have h : (relabel J e).map Complex.ofReal *ᵥ L.v = z • L.v := hz
  rw [L.value_eq h, h]

end Quench.Potts
end
