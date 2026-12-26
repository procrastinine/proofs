import Kpz.ThermalState.CommutatorBound
import Kpz.ThermalTransport.Lift
import Kpz.ThermalTransport.MomentumFlow
import Kpz.Rows.Symmetry

/-!
# Adjoints of local observables

The adjoint is an antilinear map of the local observables that commutes with translations and changes
the sign of the commutator with the Hamiltonian. An equilibrium covariance therefore has a dual, in
which the two observables are replaced by their adjoints in the opposite order. We also form the sum
of two invariant forms, whose Hilbert space controls both.
-/

noncomputable section

open Matrix Filter Kpz.ThermalState Kpz.Setting
open scoped Topology ComplexConjugate InnerProductSpace

namespace Kpz.ThermalTransport

variable {d : ℕ} [NeZero d] {η : Bond d}

/-- The adjoint of a local observable. -/
def adjoint (v : Loc d) : Loc d :=
  ⟨(Rows.Adj d).app v,by obtain ⟨r,hr⟩ := v.2; exact ⟨r,(Rows.Adj d).app_mem_HL hr⟩⟩

lemma inBox_adjoint (n : ℕ) (x : ℤ) (v : Loc d) : inBox n x (adjoint v) = (inBox n x v)ᴴ :=
  Rows.toMat_Adj _ _ _

/-- A local observable is determined by its matrices in large intervals. -/
lemma eq_of_inBox {v w : Loc d} (h : ∀ᶠ n in atTop, inBox n 0 v = inBox n 0 w) : v = w := by
  obtain ⟨r,hr⟩ := v.2
  obtain ⟨s,hs⟩ := w.2
  obtain ⟨n,h,hn⟩ := (h.and (eventually_ge_atTop (max r s))).exists
  have hr' : r ≤ n := (le_max_left _ _).trans hn
  have hs' : s ≤ n := (le_max_right _ _).trans hn
  have h₁ : (v : Hs d) ∈ HL (Iv (0-((n:ℤ)+1)) (edges n+1)) :=
    HL_mono (Rows.Iv_subset (by omega) (by unfold edges; push_cast; omega)) hr
  have h₂ : (w : Hs d) ∈ HL (Iv (0-((n:ℤ)+1)) (edges n+1)) :=
    HL_mono (Rows.Iv_subset (by omega) (by unfold edges; push_cast; omega)) hs
  exact Subtype.ext ((emb_eq_of_mem h₁).symm.trans ((congrArg (emb _ _) h).trans (emb_eq_of_mem h₂)))

lemma adjoint_add (v w : Loc d) : adjoint (v+w) = adjoint v + adjoint w :=
  Subtype.ext ((Rows.Adj d).app_add _ _)

lemma adjoint_smul (z : ℂ) (v : Loc d) : adjoint (z • v) = conj z • adjoint v := by
  refine eq_of_inBox (Eventually.of_forall fun n => ?_)
  rw [inBox_adjoint]
  unfold inBox
  rw [Submodule.coe_smul_of_tower,Submodule.coe_smul_of_tower,toMat_smul,toMat_smul,
    conjTranspose_smul]
  exact congrArg (_ • ·) (Rows.toMat_Adj _ _ _).symm

lemma adjoint_adjoint (v : Loc d) : adjoint (adjoint v) = v :=
  eq_of_inBox (Eventually.of_forall fun n => by
    rw [inBox_adjoint,inBox_adjoint,conjTranspose_conjTranspose])

lemma adjoint_translate (x : ℤ) (v : Loc d) : adjoint (translate x v) = translate x (adjoint v) :=
  eq_of_inBox (Eventually.of_forall fun n => by
    rw [inBox_adjoint,show (0:ℤ) = -x+x by ring,inBox_translate,inBox_translate,inBox_adjoint])

lemma adjoint_commutator (v : Loc d) : adjoint (η.Kloc v) = -η.Kloc (adjoint v) := by
  rw [← map_neg]
  refine eq_of_inBox ?_
  filter_upwards [inBox_commutator η v,inBox_commutator η (-adjoint v)] with n h₁ h₂
  have h₃ : inBox n 0 (-adjoint v) = -(inBox n 0 v)ᴴ := by
    rw [← inBox_adjoint,← neg_one_smul ℂ (adjoint v)]
    unfold inBox
    rw [Submodule.coe_smul_of_tower,toMat_smul,neg_one_smul]
  rw [inBox_adjoint,h₁,h₂,h₃,conjTranspose_sub,conjTranspose_mul,conjTranspose_mul,
    chain_Hermitian]
  simp only [mul_neg,neg_mul]
  abel

lemma supported_adjoint {v : Loc d} {r : ℕ} (h : Supported v r) : Supported (adjoint v) r :=
  (Rows.Adj d).app_mem_HL h

lemma norm_adjoint (v : Loc d) : ‖adjoint v‖ = ‖v‖ := (Rows.Adj d).norm_app _

namespace InvariantForm
variable (F F' : InvariantForm η)

lemma add_right (v w u : Loc d) : F.Q v (w+u) = F.Q v w + F.Q v u := by
  rw [← F.hermitian,F.add,map_add,F.hermitian,F.hermitian]

lemma smul_right (z : ℂ) (v w : Loc d) : F.Q v (z • w) = z*F.Q v w := by
  rw [← F.hermitian,F.smul,map_mul,F.hermitian,Complex.conj_conj]

/-- The form in which both observables are replaced by their adjoints in the opposite order. -/
def dual : InvariantForm η where
  Q v w := F.Q (adjoint w) (adjoint v)
  hermitian _ _ := F.hermitian _ _
  add v w u := by rw [adjoint_add,F.add_right]
  smul z v w := by rw [adjoint_smul,F.smul_right]
  nonneg _ := F.nonneg _
  invariant x v w := by rw [adjoint_translate,adjoint_translate,F.invariant]
  symmetric v w := by
    rw [adjoint_commutator,adjoint_commutator,← neg_one_smul ℂ (η.Kloc (adjoint v)),
      ← neg_one_smul ℂ (η.Kloc (adjoint w)),F.smul_right,F.smul,F.symmetric,map_neg,map_one]
  C := F.C
  B := F.B
  coefficient := F.coefficient
  growth := F.growth
  diagonal v r hv := by
    have h := F.diagonal (adjoint v) r (supported_adjoint hv)
    rwa [norm_adjoint] at h

/-- The sum of two invariant forms. -/
def sum : InvariantForm η where
  Q v w := F.Q v w + F'.Q v w
  hermitian v w := by rw [map_add,F.hermitian,F'.hermitian]
  add v w u := by rw [F.add,F'.add]; ring
  smul z v w := by rw [F.smul,F'.smul]; ring
  nonneg v := by rw [Complex.add_re]; exact add_nonneg (F.nonneg v) (F'.nonneg v)
  invariant x v w := by rw [F.invariant,F'.invariant]
  symmetric v w := by rw [F.symmetric,F'.symmetric]
  C := F.C+F'.C
  B := max F.B F'.B
  coefficient := F.coefficient.trans (le_add_of_nonneg_right F'.C_pos.le)
  growth := F.growth.trans (le_max_left _ _)
  diagonal v r hv := by
    have h₁ := F.C_pos
    have h₂ := F'.C_pos
    have h₃ := F.B_pos
    have h₄ := F'.B_pos
    have h₅ : F.B^(r+r) ≤ (max F.B F'.B)^(r+r) := by gcongr; exact le_max_left _ _
    have h₆ : F'.B^(r+r) ≤ (max F.B F'.B)^(r+r) := by gcongr; exact le_max_right _ _
    obtain ⟨M,hM⟩ : ∃ M, M = (max F.B F'.B)^(r+r) := ⟨_,rfl⟩
    rw [← hM] at h₅ h₆ ⊢
    have h₇ : 0 ≤ M := le_trans (by positivity) h₅
    calc _ ≤ F.C^2*F.B^(r+r)*‖v‖*‖v‖ + F'.C^2*F'.B^(r+r)*‖v‖*‖v‖ :=
          (norm_add_le _ _).trans (add_le_add (F.diagonal v r hv) (F'.diagonal v r hv))
      _ ≤ F.C^2*M*‖v‖*‖v‖ + F'.C^2*M*‖v‖*‖v‖ := by gcongr
      _ = (F.C^2+F'.C^2)*M*‖v‖*‖v‖ := by ring
      _ ≤ (F.C+F'.C)^2*M*‖v‖*‖v‖ := by gcongr; nlinarith [mul_pos h₁ h₂]

lemma norm_sq (v : Loc d) : ‖F.embed v‖^2 = (F.Q v v).re := by
  rw [← F.inner_embed,inner_self_eq_norm_sq_to_K]
  norm_cast

lemma norm_sum_sq (v : Loc d) : ‖(F.sum F').embed v‖^2 = ‖F.embed v‖^2 + ‖F'.embed v‖^2 := by
  rw [norm_sq,norm_sq,norm_sq]; exact Complex.add_re _ _

lemma norm_dual (v : Loc d) : ‖F.dual.embed v‖ = ‖F.embed (adjoint v)‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),norm_sq,norm_sq]; rfl

end InvariantForm
end Kpz.ThermalTransport
