import Kpz.ThermalFlow.EmbeddedMean
import Kpz.ThermalCurrent.VertexGradeBounds

/-!
# The smooth estimate for a graded sweep

The linear generator of the approximating flow contains an inverse
spectral scale. Hence each commutator of the test with an unscaled
register spin carries the same inverse scale in the mean estimate.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.Rows.Finite
open Kpz.LaxFamily Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.Yangian
open Kpz.ThermalState Kpz.ThermalState.Block Kpz.ThermalCurrent Kpz.Yangian.Cells
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Kronecker

namespace Kpz.ThermalFlow

variable {α γ : Type} [Fintype α] [DecidableEq α] [Fintype γ] [DecidableEq γ]
    {N d n : ℕ} {G : LieAlg N} {A : Rep G α} {V : Rep G (Fin d)}

open Turn Laurent

variable {ι : Type} [Fintype ι] [DecidableEq ι]
    {S : Set (Mat α)} {T : Set (Mat γ)} {P : Obs d n}
    {U : Joint α d n} {W : Joint γ d n} {M L E : ℝ}

open Sparse

variable {R : Gate α d} {σ B : ℝ}

lemma map_ad (f : Emb α γ) (X Y : Mat α) :
    adM (f X) (f Y) = f (adM X Y) := by rw [ad_apply,ad_apply,map_sub,map_mul,map_mul]

lemma map_valid (f : Emb α γ) {X : Mat α} (h : Turn.Valid X) : Turn.Valid (f X) := by
  constructor
  · rw [← star_adj,h.1,map_neg]
  rw [← star_adj,← map_mul,h.2,map_one]

lemma lifted_sweep (f : Emb α γ) (R : Gate α d) (X : Joint γ d n) :
    path (fun i : Fin n => extendStar _ f (R.Rg i)) univ (Real.pi/2) X =
      (extendStar _ f R.Ug)ᴴ * X * extendStar _ f R.Ug := by
  simp only [path,product,Fin.sort_univ,at_half,Gate.Ug,lI,map_list_prod,List.map_map,
    Function.comp_def]

lemma lifted_flow (f : Emb α γ) {Y Z : Mat α} {z : ℂ} (h : ‖Y - z • flow Z 1‖ ≤ B) :
    ‖f Y - z • flow (f Z) 1‖ ≤ B := by
  have he : f (flow Z 1) = flow (f Z) 1 := map_flow f.toAlgHom _
  rw [← he,← map_smul,← map_sub]
  exact (NonUnitalStarAlgHom.norm_apply_le f _).trans h

lemma set_control (hσ : 0 < σ) (f : Emb α γ) {X : Joint γ d n}
    (hx : Slow (f '' Set.range A.T) E X) (a : Fin N) :
    ‖adM (auxHom γ _ (f (flowCoeff A σ a))) X‖ ≤ Real.pi / σ * E := by
  rw [flowCoeff,map_smul,map_smul,ad_apply,smul_mul_assoc,Matrix.mul_smul,← smul_sub,
    norm_smul,norm_mul,norm_mul,Complex.norm_I,mul_one,norm_inv,
    Complex.norm_of_nonneg hσ.le,Complex.norm_of_nonneg Real.pi_pos.le,← div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left (hx _ ⟨_,⟨a,rfl⟩,rfl⟩) (by positivity)

theorem graded_mean [NeZero d] {J : Type*} [Fintype J] {Q : PairSpectrum A V J}
    {g : J → ℕ} {l : ℕ} (h : GradeClusters Q g R σ B l)
    (hv : V.cT ≠ 0) (hσ : 0 < σ) (hB : 0 ≤ B)
    (hp : 0 ≤ P) (hn : ntr P = 1) (hi : SpinInvariant V P) :
    Mean P (Set.range A.T) R.Ug
      (meanLoss V n (Real.pi * B / σ) (pairFlowCost V B / σ))
      (Turn.cost V * n * (Real.pi / σ)) := by
  obtain ⟨z,hz,hd⟩ := h.approx hB hσ
  let Z := ((Real.pi:ℂ) * Complex.I) • scaledPair A V σ
  have hf := (pair_flow A V σ).linear n
  have hg := flowCoeff_comm hv hσ (h.bound_pair hB)
  have he := div_nonneg (pairFlowCost_nonneg V hB) hσ.le
  intro γ _ _ _ f E hE X hx
  let F := extendStar (Cfg d n) f
  have hh : LinearGate V (fun a => f (flowCoeff A σ a)) 0
      (fun i : Fin n => F (thA i Z)) := by
    intro i
    simp only [F,Z,hf i,map_add,map_smul,map_one,map_sum,map_mul,extendStar_aux,extendStar_site]
  have hF (i : Fin n) : (F (thA i Z))ᴴ = -F (thA i Z) := by
    rw [← star_adj,skew_vertex (pair_flow_skew A V σ),map_neg]
  have hG (a b : Fin N) : ‖adM (f (flowCoeff A σ a)) (f (flowCoeff A σ b))‖ ≤
      pairFlowCost V B / σ := by
    rw [map_ad]
    exact (NonUnitalStarAlgHom.norm_apply_le f _).trans (hg a b)
  rw [← lifted_sweep,mul_assoc (Turn.cost V * n)]
  exact smooth_path hh hp hn hi (fun i => map_valid F (valid_vertex h.valid i))
    hF hz (fun i => lifted_flow F (embed_flow hd i)) he hG (by positivity)
    (set_control hσ f hx)

end Kpz.ThermalFlow
