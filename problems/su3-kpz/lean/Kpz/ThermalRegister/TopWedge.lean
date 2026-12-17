import Kpz.LaxFamily.WedgeRep
import Kpz.ThermalRegister.PowerIsometry

/-!
# The determinant line of an invariant subspace

If an operator preserves the range of a projection, its infinitesimal
exterior action on the top wedge of that range is scalar. The scalar
is the trace restricted to the range. One line works simultaneously
for every operator preserving the subspace.
-/

noncomputable section
set_option linter.unusedSectionVars false

open Matrix Finset Kpz.LaxFamily Kpz.Yangian Kpz.ThermalCurrent Kpz.CurrentBound
open scoped Kronecker Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace Kpz.ThermalRegister.Casimir

variable {N d n : ℕ} {G : LieAlg N} {V : Rep G (Fin n)} {S : Setting N d}
variable {a m : ℕ} {Q P : One n} {r : Fin n → ℂ}

lemma wedge_vanish (w : Fin m ≃ WIdx n a) (z : Fin m)
    (hz : ∀ i, i ∈ (w z).1 ↔ r i = 1) (hr : ∀ i, r i = 0 ∨ r i = 1)
    {M : One n} (hm : Matrix.diagonal r * M * Matrix.diagonal r = M * Matrix.diagonal r)
    (i : Fin m) (p q : Fin n) (hpq : p ≠ q) :
    M p q * wedgeE w p q i z = 0 := by
  rw [wedgeE_apply]
  split
  next h =>
    obtain ⟨hq,_,he⟩ := h
    have hne : p ∉ (w z).1 := by
      intro hp
      have ha := Finset.mem_erase.mpr ⟨hpq,hp⟩
      rw [he] at ha
      exact Finset.notMem_erase p _ ha
    have hp := (hr p).resolve_right (mt (hz p).mpr hne)
    have ht := congrArg (fun X => X p q) hm
    simp only [Matrix.mul_diagonal,Matrix.diagonal_mul,hp,(hz q).mp hq,mul_one,zero_mul] at ht
    rw [← ht,zero_mul]
  rw [mul_zero]

lemma wedge_entry (w : Fin m ≃ WIdx n a) (z : Fin m)
    (hz : ∀ i, i ∈ (w z).1 ↔ r i = 1) (hr : ∀ i, r i = 0 ∨ r i = 1)
    {M : One n} (hm : Matrix.diagonal r * M * Matrix.diagonal r = M * Matrix.diagonal r)
    (i : Fin m) :
    wedgeOf w M i z = if i=z then trace (M * Matrix.diagonal r) else 0 := by
  have he (p : Fin n) :
      ∑ q, M p q * wedgeE w p q i z = M p p * wedgeE w p p i z := by
    exact Finset.sum_eq_single p (fun q _ h => wedge_vanish w z hz hr hm i p q h.symm)
      (by simp)
  simp only [wedgeOf,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,he,wedgeE_diag_apply]
  by_cases hi : i=z
  · subst i
    rw [ite_eq_left rfl,Matrix.trace]
    refine sum_congr rfl fun p _ => ?_
    rcases hr p with h|h <;> simp [Matrix.mul_diagonal,hz,h]
  simp [hi]

def wedgeAction (w : Fin m ≃ WIdx n a) (Q : One n) : One n →ₗ[ℂ] One m where
  toFun M := wedgeOf w (Qᴴ * M * Q)
  map_add' X Y := by rw [Matrix.mul_add,Matrix.add_mul,wedgeOf_add]
  map_smul' z X := by rw [mul_smul_comm,smul_mul_assoc,wedgeOf_smul]; rfl

lemma wedgeAction_herm (w : Fin m ≃ WIdx n a) (Q : One n)
    {M : One n} (hh : Mᴴ=M) :
    (wedgeAction w Q M)ᴴ = wedgeAction w Q M := by
  change (wedgeOf w _)ᴴ = wedgeOf w _
  rw [wedgeOf_conjTranspose,conjTranspose_mul,conjTranspose_mul,
    conjTranspose_conjTranspose,hh,Matrix.mul_assoc]

lemma wedgeAction_ad (w : Fin m ≃ WIdx n a) (hQ : Q*Qᴴ=1) (X Y : One n) :
    adM (wedgeAction w Q X) (wedgeAction w Q Y) = wedgeAction w Q (adM X Y) := by
  have h (X Y : One n) : Qᴴ*X*Q*(Qᴴ*Y*Q) = Qᴴ*(X*Y)*Q := by
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc _ Q Qᴴ,hQ,Matrix.mul_one,
      Matrix.mul_assoc Qᴴ X Y]
  rw [ad_apply,ad_apply]
  change wedgeOf w _ * wedgeOf w _ - wedgeOf w _ * wedgeOf w _ = wedgeOf w _
  rw [wedgeOf_comm,h,h,Matrix.mul_sub,Matrix.sub_mul]


lemma invariant_coordinates (hQ : Qᴴ*Q=1) (hp : P = Q * Matrix.diagonal r * Qᴴ)
    {M : One n} (hm : P * M * P = M * P) :
    Matrix.diagonal r * (Qᴴ*M*Q) * Matrix.diagonal r =
      Qᴴ*M*Q * Matrix.diagonal r := by
  have he := congrArg (fun X => Qᴴ*X*Q) hm
  change Qᴴ*(P*M*P)*Q = Qᴴ*(M*P)*Q at he
  have hl : Qᴴ*P = Matrix.diagonal r*Qᴴ := by
    rw [hp,← Matrix.mul_assoc,← Matrix.mul_assoc,hQ,Matrix.one_mul]
  have hr : P*Q = Q*Matrix.diagonal r := by
    rw [hp,Matrix.mul_assoc,hQ,Matrix.mul_one]
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,hl,Matrix.mul_assoc _ P Q,hr,
    Matrix.mul_assoc (Qᴴ) _ Q,Matrix.mul_assoc M P Q,hr] at he
  simpa only [Matrix.mul_assoc] using he

lemma top_wedge_with (w : Fin m ≃ WIdx n a) (z : Fin m)
    (hz : ∀ i, i ∈ (w z).1 ↔ r i = 1) (hr : ∀ i, r i = 0 ∨ r i = 1)
    (hQ : Qᴴ*Q=1) (hQ' : Q*Qᴴ=1) (hp : P = Q * Matrix.diagonal r * Qᴴ) :
    ∃ (L : One n →ₗ[ℂ] One m) (Z : Matrix (Fin m) Unit ℂ), Z ≠ 0 ∧
      (∀ M, Mᴴ=M → (L M)ᴴ=L M) ∧ (∀ X Y, adM (L X) (L Y) = L (adM X Y)) ∧
      ∀ M, P*M*P=M*P → L M * Z = trace (M*P) • Z := by
  let Z := Matrix.single z () (1:ℂ)
  refine ⟨wedgeAction w Q,Z,?_,fun _ h => wedgeAction_herm w Q h,
    wedgeAction_ad w hQ',?_⟩
  · intro he
    have h := congrArg (fun Y => Y z ()) he
    simp [Z] at h
  intro M h
  have ht : trace (Qᴴ*M*Q * Matrix.diagonal r) = trace (M*P) := by
    rw [Matrix.mul_assoc,Matrix.mul_assoc,Matrix.trace_mul_comm Qᴴ,
      Matrix.mul_assoc,hp]
  change wedgeOf w (Qᴴ*M*Q) * Z = _
  ext i j
  have he := wedge_entry w z hz hr (invariant_coordinates hQ hp h) i
  rw [ht] at he
  simpa [Z,Matrix.mul_apply,Matrix.single_apply,eq_comm] using he

theorem top_wedge (hh : Pᴴ=P) (hi : P*P=P) :
    ∃ (m : ℕ) (L : One n →ₗ[ℂ] One m) (Z : Matrix (Fin m) Unit ℂ), Z ≠ 0 ∧
      (∀ M, Mᴴ=M → (L M)ᴴ=L M) ∧ (∀ X Y, adM (L X) (L Y) = L (adM X Y)) ∧
      ∀ M, P*M*P=M*P → L M * Z = trace (M*P) • Z := by
  obtain ⟨Q,r,hQ,hQ',hp,hr⟩ := projection_diagonal hh hi
  let I := Finset.univ.filter fun i => r i = 1
  let w := (Fintype.equivFin (WIdx n I.card)).symm
  let z := w.symm ⟨I,rfl⟩
  have hz (i : Fin n) : i ∈ (w z).1 ↔ r i = 1 := by simp [z,I]
  exact ⟨_,top_wedge_with w z hz hr hQ hQ' hp⟩

end Kpz.ThermalRegister.Casimir
