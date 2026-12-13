module

public import Quench.Protocol.Preparation

/-!
# Thermal overlaps in finite systems

Two orthonormal eigenbases give the overlap estimate for any
unitary test. A family of Gibbs preparations whose fields have
ordered expansions then satisfies the real replacement estimate
with constants independent of the dimensions.
-/

@[expose] public section
noncomputable section

open Filter Set Topology Complex

namespace Quench.Protocol

open scoped InnerProductSpace

namespace State

variable {J H : Type*} [Fintype J] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (σ ρ : State J H) (V : H ≃ₗᵢ[ℂ] H)

def echo := ∑ j, (σ.weight j : ℂ) * ⟪σ.basis j,V (σ.basis j)⟫_ℂ

def mixedEcho (e : ℝ) :=
  ∑ j, ∑ k, ((σ.weight j ^ (1-e) * ρ.weight k ^ e : ℝ) : ℂ) *
    ⟪σ.basis j,ρ.basis k⟫_ℂ * ⟪ρ.basis k,V (σ.basis j)⟫_ℂ

theorem mixedEcho_zero : σ.mixedEcho ρ V 0 = σ.echo V := by
  simp only [mixedEcho,echo,sub_zero,Real.rpow_one,Real.rpow_zero,mul_one,mul_assoc,
    ← Finset.mul_sum,ρ.basis.sum_inner_mul_inner]

variable {σ ρ} (hσ : σ.Faithful) (hρ : ρ.Faithful)

def overlapPair (hσ : σ.Faithful) (hρ : ρ.Faithful) : GibbsPair J J where
  p := σ.weight
  q := ρ.weight
  overlap t := ⟪σ.basis t.1,ρ.basis t.2⟫_ℂ
  positive := hσ
  reference := hρ
  prepared_mass := σ.mass
  reference_mass := ρ.mass
  row j := by dsimp only; rw [ρ.basis.sum_sq_norm_inner_left,σ.basis.norm_eq_one,one_pow]
  column k := by dsimp only; rw [σ.basis.sum_sq_norm_inner_right,ρ.basis.norm_eq_one,one_pow]

theorem overlapPair_entropy : (overlapPair hσ hρ).entropy = σ.relative ρ := by
  rw [GibbsPair.entropy,Fintype.sum_prod_type,σ.relative_expand]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  simp only [GibbsPair.weight,GibbsPair.logRatio,overlapPair,transition]
  rw [Real.log_div (hρ k).ne' (hσ j).ne',neg_sub,norm_inner_symm]

theorem mixedEcho_change_sq {e : ℝ} (he : 0 ≤ e) (he' : e ≤ 1/2)
    (hσ : σ.Faithful) (hρ : ρ.Faithful) :
    ‖σ.mixedEcho ρ V e - σ.echo V‖^2 ≤ 2*e*σ.relative ρ := by
  let v := fun t : J × J => ⟪ρ.basis t.2,V (σ.basis t.1)⟫_ℂ
  have hv (j : J) : ∑ k, ‖v (j,k)‖^2 ≤ 1 := by
    dsimp [v]
    rw [ρ.basis.sum_sq_norm_inner_right,V.norm_map,σ.basis.norm_eq_one,one_pow]
  have heq (s : ℝ) : (overlapPair hσ hρ).reading v s = σ.mixedEcho ρ V s := by
    rw [GibbsPair.reading,Fintype.sum_prod_type]
    rfl
  rw [← σ.mixedEcho_zero ρ V,← heq,← heq,← overlapPair_entropy hσ hρ]
  exact GibbsPair.change_sq _ hv he he'

end State

variable {ι κ α : Type*} [Fintype α] {l : Filter ι} {W : ι → Marks α}
    {J H : ι → Type*} [∀ i, Fintype (J i)] [∀ i, NormedAddCommGroup (H i)]
    [∀ i, InnerProductSpace ℂ (H i)] {σ ρ : ∀ i, State (J i) (H i)}
    {T : ∀ i, H i →ₗ[ℂ] H i} {p : ι → ℝ} {s R C b : ℝ}

theorem replaceable_of_gibbs (ha : AngleBound W C b) (hr : 0 ≤ R)
    (hρ : ∀ i, (ρ i).Faithful) (hf : ∀ i, FieldSeries W i (ρ i) (T i) R)
    (hg : ∀ i, GibbsShift (ρ i) (σ i) (T i) s (p i))
    (V : ∀ i, (κ → ℝ) → H i ≃ₗᵢ[ℂ] H i) {F : ℝ → ι → (κ → ℂ) → ℂ}
    (hF : ∀ e ∈ Ioo (0:ℝ) (1/2), ∀ i t, F e i (actual t) = (σ i).mixedEcho (ρ i) (V i t) e) :
    Replaceable l F (fun i t => (σ i).echo (V i t)) := by
  let K := |s| * fieldScale α C b R
  refine ⟨entropyCap b K K,fun e he => .of_forall fun i t => ?_⟩
  rw [hF e he]
  exact (State.mixedEcho_change_sq _ he.1.le he.2.le (hg i).faithful (hρ i)).trans
    (mul_le_mul_of_nonneg_left ((hf i).prepared ha hr (hρ i) (hg i))
      (mul_nonneg (by norm_num) he.1.le))

theorem pressure_of_gibbs (ha : AngleBound W C b) (hr : 0 ≤ R)
    (hρ : ∀ i, (ρ i).Faithful) (hf : ∀ i, FieldSeries W i (ρ i) (T i) R)
    (hg : ∀ i, GibbsShift (ρ i) (σ i) (T i) s (p i))
    {h : Profile α} (hh : ∃ R, BoundedField h R)
    (hp : ∀ i, (p i:ℂ) = partition (W i) h) : Pressure l W h p :=
  ⟨hh,hp,_,Real.exp_pos _,.of_forall fun i => (hf i).partition_lower ha hr (hρ i) (hg i)⟩

end Quench.Protocol
end
