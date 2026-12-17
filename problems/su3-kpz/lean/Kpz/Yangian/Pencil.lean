import Kpz.Yangian.Local

/-!
# Uniqueness of a continuous matrix intertwiner

An affine line of spectral parameters gives a linear equation
`t A(D(t)) = B(D(t))` in the matrix difference. Once `A` is injective
each nonzero difference supplies an eigenvector for the same fixed
endomorphism. There are only finitely many eigenvalues, so continuity
eliminates every difference, also at coincident rapidities.
-/

noncomputable section

open Matrix Kpz.LaxFamily

namespace Kpz.Yangian

/-- The finite-dimensional argument requires no invertibility or
analyticity of the unknown matrices. -/
theorem pencil_zero {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace E] [T2Space E]
    [AddCommGroup F] [Module ℝ F] (A B : E →ₗ[ℝ] F)
    (ha : ∀ x, A x = 0 → x = 0)
    {D : ℝ → E} (hd : Continuous D) (he : ∀ t, t • A (D t) = B (D t)) :
    D = fun _ => 0 := by
  obtain ⟨L,hL⟩ := A.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot'.mpr ha)
  let M : Module.End ℝ E := L.comp B
  apply Continuous.ext_on (M.finite_hasEigenvalue.countable.dense_compl ℝ) hd continuous_const
  intro t ht
  by_contra h
  apply ht
  apply Module.End.hasEigenvalue_iff.mpr
  intro hz
  have hm : D t ∈ M.eigenspace t := by
    rw [Module.End.mem_eigenspace_iff]
    change L (B (D t)) = t • D t
    rw [← he, map_smul, ← LinearMap.comp_apply, hL, LinearMap.id_apply]
  rw [hz] at hm
  exact h ((Submodule.mem_bot ℝ).mp hm)

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}

private def commProbe (S T : Fin N → Matrix ι ι ℂ) :
    Matrix ι ι ℂ →ₗ[ℂ] ℂ × (Fin N → Matrix ι ι ℂ) × (Fin N → Matrix ι ι ℂ) where
  toFun D := (trace D, fun a => adM (S a) D, fun a => adM (T a) D)
  map_add' D E := by simp only [trace_add, map_add]; rfl
  map_smul' c D := by simp only [trace_smul, map_smul]; rfl

private def intertwinerProbe (X Y : Fin N → Matrix ι ι ℂ) :
    Matrix ι ι ℂ →ₗ[ℂ] ℂ × (Fin N → Matrix ι ι ℂ) × (Fin N → Matrix ι ι ℂ) where
  toFun D := (0, 0, fun a => D * X a - Y a * D)
  map_add' D E := by
    simp only [add_mul, mul_add, add_sub_add_comm, Prod.mk_add_mk, add_zero]
    rfl
  map_smul' c D := by
    simp only [smul_mul_assoc, mul_smul_comm, ← smul_sub, RingHom.id_apply, Prod.smul_mk,
      smul_zero]
    rfl

/-- Additional linear constraints may be essential when two evaluation
parameters coincide. The projected equations then separate the copies
that the leading term cannot distinguish. -/
theorem continuous_intertwiner_zero_with {F : Type*} [AddCommGroup F] [Module ℂ F]
    (P : Matrix ι ι ℂ →ₗ[ℂ] F) {S T X Y : Fin N → Matrix ι ι ℂ}
    (hi : ∀ D, P D = 0 → trace D = 0 → (∀ a, adM (S a) D = 0) →
      (∀ a, adM (T a) D = 0) → D = 0)
    {D : ℝ → Matrix ι ι ℂ} (hd : Continuous D) (hp : ∀ t, P (D t) = 0)
    (ht : ∀ t, trace (D t) = 0)
    (hs : ∀ t a, adM (S a) (D t) = 0)
    (hj : ∀ t a, D t * (X a + (t : ℂ) • T a) = (Y a + (t : ℂ) • T a) * D t) :
    D = fun _ => 0 := by
  apply pencil_zero (((commProbe S T).prod P).restrictScalars ℝ)
    (((intertwinerProbe X Y).prod (0 : Matrix ι ι ℂ →ₗ[ℂ] F)).restrictScalars ℝ) _ hd
  · intro t
    rw [← Complex.coe_smul t]
    refine Prod.ext ?_ (show (t : ℂ) • P (D t) = 0 by rw [hp, smul_zero])
    change (t : ℂ) • (commProbe S T (D t)) = intertwinerProbe X Y (D t)
    simp only [commProbe, intertwinerProbe, LinearMap.coe_mk, AddHom.coe_mk, Prod.smul_mk,
      ht, hs, smul_zero, Prod.mk.injEq, true_and]
    refine ⟨by ext; simp, ?_⟩
    funext a
    have he := hj t a
    rw [mul_add, add_mul, mul_smul_comm, smul_mul_assoc] at he
    rw [Pi.smul_apply, ad_apply, smul_sub]
    exact by linear_combination (norm := abel) -he
  · intro E hE
    have hP : P E = 0 := congrArg Prod.snd hE
    replace hE : commProbe S T E = 0 := congrArg Prod.fst hE
    change (trace E, fun a => adM (S a) E, fun a => adM (T a) E) = (0,0,0) at hE
    rw [Prod.mk.injEq, Prod.mk.injEq] at hE
    exact hi E hP hE.1 (congrFun hE.2.1) (congrFun hE.2.2)

/-- Suppose the commutant of two lists of matrices contains no
traceless elements except zero. The same uniqueness holds for
traceless continuous intertwiners of the corresponding affine families. -/
theorem continuous_intertwiner_zero {S T X Y : Fin N → Matrix ι ι ℂ}
    (hi : ∀ D, trace D = 0 → (∀ a, adM (S a) D = 0) →
      (∀ a, adM (T a) D = 0) → D = 0)
    {D : ℝ → Matrix ι ι ℂ} (hd : Continuous D)
    (ht : ∀ t, trace (D t) = 0)
    (hs : ∀ t a, adM (S a) (D t) = 0)
    (hj : ∀ t a, D t * (X a + (t : ℂ) • T a) = (Y a + (t : ℂ) • T a) * D t) :
    D = fun _ => 0 := by
  exact continuous_intertwiner_zero_with (0 : Matrix ι ι ℂ →ₗ[ℂ] ℂ)
    (fun M _ => hi M) hd (fun _ => rfl) ht hs hj

end Kpz.Yangian
