import Kpz.ThermalCurrent.VertexReachDegree

/-!
# No invisible register modes

The register matrices invisible to all physical tests form a subspace
stable under every physical block of the conjugation. Triangular
conservation therefore makes the trace pairing against each charge
word invariant under the single-site channel once the lower degrees
vanish. Only fixed points of that channel matter for the argument.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.ThermalCurrent

variable {α : Type} [Fintype α] [DecidableEq α]
    {N d s : ℕ} {G : LieAlg N} {V : Rep G (Fin d)} {h : ℝ}

open Kpz.Lax Kpz.ThermalTransport.Auxiliary
open Filter Topology

namespace Reach

variable {ι : Type} {A : ι → Mat α} {g : ι → ℕ} {R : Gate α d}
    {n m : ℕ} {X Y : Mat α}

open Quadratic

def step (R : Gate α d) (i j : Fin d) : Module.End ℂ (Mat α) where
  toFun X := blkM (vcj R.R X) i j
  map_add' _ _ := by rw [map_add,blkM_add]
  map_smul' _ _ := by rw [map_smul,blkM_smul,RingHom.id_apply]

def path (R : Gate α d) : List (Fin d × Fin d) → Module.End ℂ (Mat α)
  | [] => LinearMap.id
  | (i,j)::w => (path R w).comp (step R i j)

def invisible (R : Gate α d) : Submodule ℂ (Mat α) where
  carrier := {X | ∀ w, trace (path R w X) = 0}
  zero_mem' w := by rw [map_zero,trace_zero]
  add_mem' h₁ h₂ w := by rw [map_add,trace_add,h₁ w,h₂ w,zero_add]
  smul_mem' c _ h₁ w := by rw [map_smul,trace_smul,h₁ w,smul_zero]

lemma invisible_trace (hx : X ∈ invisible R) : trace X = 0 := hx []

lemma invisible_step (hx : X ∈ invisible R) (i j : Fin d) :
    step R i j X ∈ invisible R := fun w => hx ((i,j)::w)

variable [NeZero d]

omit [NeZero d] in
lemma invisible_mean (hx : X ∈ invisible R) : Quadratic.singleton R X ∈ invisible R := by
  have he : Quadratic.singleton R X = (d:ℂ)⁻¹ • ∑ i, step R i i X := by
    rw [Quadratic.singleton,channel,LinearMap.comp_apply,contract_eq,map_one,one_mul]
    ext a b
    simp only [trR_apply,Fintype.card_fin,Matrix.smul_apply,Matrix.sum_apply,smul_eq_mul]
    rfl
  rw [he]
  exact (invisible R).smul_mem _ ((invisible R).sum_mem fun i _ => invisible_step hx i i)

omit [NeZero d] in
private lemma trace_lower {F Y : PairM α (Fin d)} (hf : F ∈ lower A g d n)
    (hy : ∀ w, degree g w < n → ∀ i j, trace (product A w * blkM Y i j) = 0) :
    trace (F * Y) = 0 := by
  unfold lower at hf
  induction hf using Submodule.span_induction with
  | mem _ hF =>
    obtain ⟨w,hw,B,rfl⟩ := hF
    rw [← conjTranspose_conjTranspose (product A w ⊗ₖ B),trace_blkM]
    simp only [conjTranspose_kronecker,blkM_kron,conjTranspose_smul,
      conjTranspose_conjTranspose,Matrix.smul_mul,trace_smul,hy w hw,smul_zero,sum_const_zero]
  | zero => rw [zero_mul,trace_zero]
  | add _ _ _ _ h₁ h₂ => rw [add_mul,trace_add,h₁,h₂,zero_add]
  | smul _ _ _ h₁ => rw [Matrix.smul_mul,trace_smul,h₁,smul_zero]

variable {U W : ι → PairM α (Fin d)} (rel : Triangular R A g U W)
include rel

lemma Triangular.constant (w : List ι)
    (hw : ∀ v, degree g v < degree g w → ∀ Y ∈ invisible R, trace (product A v * Y) = 0)
    (hx : X ∈ invisible R) :
    trace (product A w * X) = trace (product A w * Quadratic.singleton R X) := by
  have hU := trace_lower (Y := vcj R.R X) (leading rel.input w)
    (fun v hv i j => hw v hv _ (invisible_step hx i j))
  have hV := trace_lower (Y := (X ⊗ₖ (1:Mat (Fin d)))) (leading rel.output w)
    (fun v hv i j => by
      rw [blkM_kron,Matrix.mul_smul,trace_smul,hw v hv X hx,smul_zero])
  have he : trace (product U w * vcj R.R X) =
      trace (product W w * (X ⊗ₖ (1 : Mat (Fin d)))) := by
    rw [vcj_apply,← Matrix.mul_assoc _ _ R.R,trace_mul_comm _ R.R,
      ← Matrix.mul_assoc,rel.word]
    simp only [Matrix.mul_assoc,← Matrix.mul_assoc R.R R.Rᴴ,R.unit_right,one_mul]
  rw [Matrix.sub_mul,trace_sub,trace_kron_mul,sub_eq_zero] at hU hV
  rw [trR_kron_one] at hV
  rw [Quadratic.singleton,channel,LinearMap.comp_apply,contract_eq,map_one,one_mul]
  apply mul_left_cancel₀ (show (Fintype.card (Fin d):ℂ) ≠ 0 from by exact_mod_cast Fintype.card_ne_zero)
  exact hV.symm.trans (he.symm.trans hU)

/-- An irreducible set of conserved charges determines the register
through the outgoing physical sites in a finite number of steps. -/
theorem Triangular.visible (ha : ∀ i, (A i)ᴴ = A i)
    (hc : ∀ Z, (∀ i, Commute Z (A i)) → ∃ z : ℂ, Z = z • 1)
    (hf : ∀ Z, trace Z = 0 → Quadratic.singleton R Z = Z → Z = 0) :
    invisible R = ⊥ := by
  let F : Module.End ℂ (invisible R) :=
    (LinearMap.id - Quadratic.singleton R).restrict (fun Z hZ => (invisible R).sub_mem hZ (invisible_mean hZ))
  have hi : Function.Injective F := by
    apply (injective_iff_map_eq_zero F).mpr
    intro Y hY
    apply Subtype.ext
    refine hf _ (invisible_trace Y.property) ?_
    exact (sub_eq_zero.mp (congrArg Subtype.val hY)).symm
  have hs := (LinearMap.injective_iff_surjective (f := F)).mp hi
  have ho (w : List ι) : ∀ X ∈ invisible R, trace (product A w * X) = 0 := by
    induction w using WellFounded.induction (measure (degree g)).wf with
    | h w ih =>
      intro X hx
      obtain ⟨Y,hy⟩ := hs ⟨X,hx⟩
      have hy' : Y.val - Quadratic.singleton R Y.val = X := congrArg Subtype.val hy
      rw [← hy',Matrix.mul_sub,trace_sub,rel.constant w (fun v hv => ih v hv) Y.property,sub_self]
  exact eq_bot_iff.mpr (fun X hx => (Submodule.mem_bot ℂ).mpr (separate ha hc (fun w => ho w X hx)))

end Reach
end Kpz.ThermalCurrent
