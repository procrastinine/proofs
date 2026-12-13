import Kpz.Profile.ScatterProductReal

/-!
# Auxiliary similarity and the finite row trace

An invertible change of basis on the auxiliary space commutes with
every physical observable. Consequently, a scalar multiple of an
auxiliary similarity has exactly the same interval tests.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix Kpz.CurrentBound Kpz.Lax Kpz.Rows Kpz.Rows.Gate Kpz.Setting Kpz.LaxFamily
open scoped InnerProductSpace Matrix.Norms.L2Operator

namespace Kpz.Profile.Scatter

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {n d a s r : ℕ} [NeZero d]

lemma inverseAction_intertwine {D M U X : Matrix ι ι ℂ} {c : ℂ}
    (hm : IsUnit M) (hu : Uᴴ * U = 1) (he : D * (c • M) = U * D)
    (hc : D * X = X * D) :
    D * inverseAction M X = Uᴴ * X * U * D := by
  have eq : D * Ring.inverse M = c • (Uᴴ * D) := by
    apply hm.mul_right_cancel
    rw [Matrix.mul_assoc, Ring.inverse_mul_cancel _ hm, Matrix.mul_one, Matrix.smul_mul,
      ← Matrix.mul_smul, Matrix.mul_assoc, he, ← Matrix.mul_assoc, hu, Matrix.one_mul]
  rw [inverseAction, ← Matrix.mul_assoc, ← Matrix.mul_assoc, eq, Matrix.smul_mul,
    Matrix.smul_mul, ← Matrix.mul_smul, Matrix.mul_assoc Uᴴ D, hc, ← Matrix.mul_assoc,
    Matrix.mul_assoc _ D, he, ← Matrix.mul_assoc]

lemma trace_of_intertwine {D A B : Matrix ι ι ℂ} (hu : IsUnit D) (he : D * A = B * D) :
    trace A = trace B := by
  calc
    trace A = trace (Ring.inverse D * (D * A)) := by rw [Ring.inverse_mul_cancel_left _ _ hu]
    _ = trace B := by
      rw [he, Matrix.trace_mul_comm, Matrix.mul_assoc, Ring.mul_inverse_cancel _ hu,
        Matrix.mul_one]

lemma intervalTest_similarity (A B : Matrix (Cfg d r) (Cfg d r) ℂ)
    {D : Matrix ι ι ℂ} {M : Matrix (ι × Cfg d r) (ι × Cfg d r) ℂ}
    {c : ℂ} (G : Gate ι d) (hd : IsUnit D) (hm : IsUnit M)
    (he : auxHom ι (Cfg d r) D * (c • M) = G.Ug * auxHom ι (Cfg d r) D) :
    intervalTest A (inverseAction M (siteHom ι _ B)) = intervalTest A (localConjugate G B) := by
  unfold intervalTest
  apply congrArg (fun z : ℂ => ((d:ℂ)^r)⁻¹ * ((Fintype.card ι:ℂ)⁻¹ * z))
  apply trace_of_intertwine (hd.map (auxHom ι (Cfg d r)))
  rw [← Matrix.mul_assoc, aux_site_comm, Matrix.mul_assoc,
    inverseAction_intertwine hm G.Ug_unitary.1 he (aux_site_comm _ _),
    Matrix.mul_assoc (siteHom ι _ Aᴴ) (localConjugate G B)]
  rfl

lemma scaled_UgOf (X : Matrix (ι × Fin d) (ι × Fin d) ℂ) (c : ℂ) (r : ℕ) :
    UgOf (r := r) (c • X) = c ^ (lI r).length • UgOf X := by
  unfold UgOf
  induction lI r with
  | nil => simp
  | cons i l ih =>
    rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, List.length_cons, ih,
      map_smul, smul_mul_smul_comm,
      _root_.pow_succ']

lemma UgOf_intertwine {D : Matrix ι ι ℂ} {X : Matrix (ι × Fin d) (ι × Fin d) ℂ}
    {G : Gate ι d} (h : auxHom ι (Fin d) D * X = G.R * auxHom ι (Fin d) D) (r : ℕ) :
    auxHom ι (Cfg d r) D * UgOf X = G.Ug * auxHom ι (Cfg d r) D := by
  refine intertwine_word (fun j => ?_) (lI r)
  have he := congrArg (thA j) h
  simp only [map_mul, thA_aux] at he
  exact he

end Kpz.Profile.Scatter
