import Kpz.ThermalTransport.RegisterMoment

/-!
# Operator-norm control of local tests

The approximants to a product of channels are convex combinations
of finite sweeps. Both directions of a finite sweep preserve the
operator norm bound, even when the support interval grows at each step.
-/

noncomputable section
open Matrix Filter Kpz.Lax Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.ThermalState
open scoped Matrix.Norms.L2Operator Topology

namespace Kpz.ThermalTransport
open Auxiliary

variable {d r s : ℕ} [NeZero d] {η : Bond d} {β M : ℝ} {v w : Loc d}

def boxMatrix (r : ℕ) : Loc d →ₗ[ℂ] Obs d (2*r+1) where
  toFun v := toMat (-(r:ℤ)) (2*r+1) (v:Hs d)
  map_add' _ _ := toMat_add _ _ _
  map_smul' _ _ := toMat_smul _ _ _

def boxVector (r : ℕ) : Obs d (2*r+1) →ₗ[ℂ] Loc d :=
  (embL (-(r:ℤ)) (2*r+1)).codRestrict (Loc d) fun _ => emb_mem_Loc _ _ _

theorem boxVector_matrix (hv : Supported v r) : boxVector r (boxMatrix r v) = v :=
  Subtype.ext (emb_eq_of_mem hv)

theorem boxMatrix_vector (A : Obs d (2*r+1)) : boxMatrix r (boxVector r A) = A :=
  toMat_emb _ _

/-- Local test with support radius and operator norm specified separately. -/
structure Test (r : ℕ) (M : ℝ) (v : Loc d) : Prop where
  support : Supported v r
  bound : ‖boxMatrix r v‖ ≤ M

theorem test_boxVector {A : Obs d (2*r+1)} (hA : ‖A‖ ≤ M) : Test r M (boxVector r A) :=
  ⟨emb_mem _ _,by rw [boxMatrix_vector]; exact hA⟩

namespace Test

theorem nonneg (h : Test r M v) : 0 ≤ M := (norm_nonneg _).trans h.bound

theorem grow (h : Test r M v) (hrs : r ≤ s) : Test s M v := by
  refine ⟨h.support.grow hrs,?_⟩
  have he : padL d (-(s:ℤ)) (2*s+1) (s-r) (2*r+1) (boxMatrix r v) = boxMatrix s v := by
    rw [padL_apply,show -(s:ℤ)+((s-r:ℕ):ℤ) = -(r:ℤ) by omega]
    change toMat _ _ (emb _ _ (toMat (-(r:ℤ)) (2*r+1) (v:Hs d))) = _
    rw [emb_eq_of_mem h.support]
    rfl
  rw [← he]
  exact (Experiment.norm_padL_le (by omega) _ _).trans h.bound

theorem zero (r : ℕ) (hM : 0 ≤ M) : Test r M (0 : Loc d) :=
  ⟨Submodule.zero_mem _,by rw [map_zero,norm_zero]; exact hM⟩

theorem smul (h : Test r M v) (z : ℂ) : Test r (‖z‖ * M) (z • v) :=
  ⟨h.support.smul _,by rw [map_smul,norm_smul]; exact mul_le_mul_of_nonneg_left h.bound (norm_nonneg _)⟩

theorem add {D : ℝ} (h : Test r M v) (h' : Test r D w) : Test r (M+D) (v+w) :=
  ⟨h.support.add h'.support,by rw [map_add]; exact (norm_add_le _ _).trans (add_le_add h.bound h'.bound)⟩

theorem average {N : ℕ} (hN : 1 ≤ N) {f : ℕ → Loc d}
    (h : ∀ i < N, Test r M (f i)) :
    Test r M ((N:ℂ)⁻¹ • ∑ i ∈ Finset.range N, f i) := by
  have hs : Supported (∑ i ∈ Finset.range N, f i) r := by
    change (↑(∑ i ∈ Finset.range N, f i) : Hs d) ∈ _
    rw [Submodule.coe_sum]
    exact Submodule.sum_mem _ fun i hi => (h i (Finset.mem_range.mp hi)).support
  refine ⟨hs.smul _,?_⟩
  rw [map_smul,map_sum,norm_smul,norm_inv,Complex.norm_natCast]
  have hp : 0 < (N:ℝ) := by exact_mod_cast hN
  rw [inv_mul_le_iff₀ hp]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun i hi =>
    (h i (Finset.mem_range.mp hi)).bound)).trans_eq ?_)
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]

theorem thermal (h : Test r M v) (G : GibbsLimit η β) : ‖G.form.embed v‖ ≤ M := by
  apply le_of_tendsto (G.deviation_limit _)
  filter_upwards [eventually_ge_atTop r] with n hn
  have hb : ‖inBox n 0 v‖ ≤ M := by
    have he : inBox n 0 v = boxMatrix (n+1) v := by
      unfold inBox
      change _ = toMat (-((n+1:ℕ):ℤ)) (2*(n+1)+1) (v:Hs d)
      simp only [edges,Nat.cast_add,Nat.cast_one,zero_sub]
    rw [he]
    exact (h.grow (by omega)).bound
  refine (deviation_le _ _ _ (η.HZ_conjTranspose _ _)).trans ?_
  exact (Real.sqrt_le_sqrt (gibbs_square_le _ _ _ (η.HZ_conjTranspose _ _))).trans
    ((Real.sqrt_sq (norm_nonneg _)).trans_le hb)

end Test

variable {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] (R : Gate α d)

theorem sweep_norm {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {U : Matrix ι ι ℂ} (hu : Uᴴ * U = 1) (A : Matrix ι ι ℂ) :
    ‖Uᴴ * A * U‖ ≤ ‖A‖ := by
  refine (norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_right
    (norm_mul_le _ _) (norm_nonneg _)).trans_eq ?_)
  rw [Matrix.l2_opNorm_conjTranspose,norm_unitary hu,one_mul,mul_one]

theorem physicalSeed_norm (r : ℕ) (v : Loc d) : ‖physicalSeed R r v‖ ≤ ‖boxMatrix r v‖ :=
  (sweep_norm R.Ug_unitary.1 _).trans (norm_siteHom _ _)

theorem finiteSweep_test (h : Test r M v) : Test r M (finiteSweep R v r) :=
  test_boxVector ((norm_ptrA (physicalSeed R r v)).trans ((physicalSeed_norm R r v).trans h.bound))

def finiteReverse (v : Loc d) (r : ℕ) := boxVector r (R.TcA (boxMatrix r v))

theorem finiteReverse_test (h : Test r M v) : Test r M (finiteReverse R v r) := by
  refine test_boxVector ((norm_ptrA _).trans ?_)
  have he := sweep_norm (U := (R.Ug (r := 2*r+1))ᴴ)
    (by rw [Matrix.conjTranspose_conjTranspose,R.Ug_unitary.2]) (siteHom α _ (boxMatrix r v))
  rw [Matrix.conjTranspose_conjTranspose] at he
  exact he.trans ((norm_siteHom _ _).trans h.bound)

end Kpz.ThermalTransport
