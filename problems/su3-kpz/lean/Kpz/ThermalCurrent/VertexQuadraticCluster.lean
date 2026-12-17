import Kpz.ThermalCurrent.VertexQuadraticTest
import Kpz.ThermalCurrent.VertexQuadraticCesaro

/-!
# Existence of a common Cesàro cluster point

The endpoint constraints are closed and convex. In finite dimension
they determine a compact region, so one subsequence works for every
register test at once.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.ThermalCurrent

variable {α : Type} [Fintype α] [DecidableEq α]
    {N d s : ℕ} {G : LieAlg N} {V : Rep G (Fin d)}

namespace Quadratic

open Kpz.ThermalRegister

open Kpz.Lax Kpz.Setting Kpz.ThermalState Kpz.ThermalState.Block Kpz.ThermalTransport.Auxiliary
open scoped MatrixOrder ComplexOrder InnerProductSpace

variable {ρ X Y : Mat α}

variable [NeZero d] {η : Bond d} {β u : ℝ}

open Kpz.ThermalTransport Kpz.ThermalRegister.Response

namespace Endpoint

variable {I : Type} {L : I → Mat α} {ε a : ℝ}


variable {R : Gate α d} {T : Fin N → Mat α} {E : Bool → PairM α (Fin d)}
    {n m : ℕ}

open Filter Topology

def region (T : Fin N → Mat α) (L : I → Mat α) (ε a : ℝ) : Set (Mat α) :=
  {D | Dᴴ = D ∧ (∀ i, Commute D (T i)) ∧ Smooth L ε (D - 1) a}

private theorem closed (T : Fin N → Mat α) (L : I → Mat α) (ε a : ℝ) :
    IsClosed (region T L ε a) := by
  have he (X : Mat α) : Smooth L ε X a ↔ ‖X‖ ≤ a ∧
      (∀ i, ‖adM (L i) X‖ ≤ ε*a) ∧ ∀ i j, ‖adM (L i) (adM (L j) X)‖ ≤ ε^2*a :=
    ⟨fun h => ⟨h.norm,h.first,fun i j => by rw [sq,mul_assoc]; exact ((h.next j).first i)⟩,
      fun h => Smooth.of_bounds h.1 h.2.1 h.2.2⟩
  simp only [region,he,commute_iff_eq,Set.ofPred_and,Set.ofPred_forall]
  refine (isClosed_eq continuous_id.matrix_conjTranspose continuous_id).inter
    ((isClosed_iInter (fun i => isClosed_eq (continuous_id.mul continuous_const)
      (continuous_const.mul continuous_id))).inter ?_)
  have hc := continuous_id (X:=Mat α) |>.sub (continuous_const (y:=(1:Mat α)))
  have hu (i) := (adM (L i)).continuous_of_finiteDimensional
  exact (isClosed_le hc.norm continuous_const).inter
    ((isClosed_iInter fun i => isClosed_le ((hu i).comp hc).norm continuous_const).inter
      (isClosed_iInter fun i => isClosed_iInter fun j =>
        isClosed_le ((hu i).comp ((hu j).comp hc)).norm continuous_const))

private theorem convex (T : Fin N → Mat α) (L : I → Mat α) (a : ℝ) (he : 0 ≤ ε) :
    Convex ℝ (region T L ε a) := by
  rintro X ⟨hx,hx',hx''⟩ Y ⟨hy,hy',hy''⟩ s t hs ht h
  refine ⟨?_,fun i => ((hx' i).smul_left _).add_left ((hy' i).smul_left _),?_⟩
  · rw [conjTranspose_add,conjTranspose_smul,conjTranspose_smul,hx,hy,star_trivial,star_trivial]
  have hu : s • X + t • Y - 1 = (s:ℂ) • (X-1) + (t:ℂ) • (Y-1) := by
    rw [Complex.coe_smul,Complex.coe_smul,smul_sub,smul_sub,sub_add_sub_comm,← add_smul,h,one_smul]
  rw [hu]
  refine ((hx''.smul s).add (hy''.smul t)).mono he ?_
  rw [Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg hs,abs_of_nonneg ht,← add_mul,h,one_mul]

def barycenter (D : ℕ → Mat α) (n : ℕ) := (n:ℝ)⁻¹ • ∑ i ∈ range n, D i

private lemma bary_test (D : ℕ → Mat α) (X : Mat α) (n : ℕ) :
    evaluate (barycenter D n) X = avg (fun i => evaluate (D i) X) n := by
  rw [barycenter,evaluate,← Complex.coe_smul,Matrix.smul_mul,Finset.sum_mul,ntr_smul,
    ntr_sum,Complex.re_ofReal_mul,Complex.re_sum]
  rfl

theorem cluster {D : ℕ → Mat α} (he : 0 ≤ ε) (hd : ∀ n, D n ∈ region T L ε a) :
    ∃ ρ ∈ region T L ε a, ∃ φ : ℕ → ℕ, Tendsto φ atTop atTop ∧
      ∀ X, Tendsto (avg (fun n => evaluate (D n) X) ∘ φ) atTop (𝓝 (evaluate ρ X)) := by
  have hc : IsCompact (region T L ε a) := by
    refine (isCompact_closedBall (1:Mat α) a).of_isClosed_subset (closed _ _ _ _) ?_
    intro X hX
    rw [Metric.mem_closedBall,dist_eq_norm]
    exact hX.2.2.norm
  have h (n : ℕ) : barycenter D (n+1) ∈ region T L ε a := by
    rw [barycenter,Finset.smul_sum]
    exact (convex _ _ a he).sum_mem (fun _ _ => by positivity)
      (by rw [sum_const,card_range,nsmul_eq_mul,mul_inv_cancel₀ (by positivity)]) (fun i _ => hd i)
  obtain ⟨ρ,hρ,φ,hφ,ht⟩ := hc.tendsto_subseq h
  refine ⟨ρ,hρ,fun i => φ i+1,(tendsto_add_atTop_nat 1).comp hφ.tendsto_atTop,fun X => ?_⟩
  have hu : Continuous (fun A => evaluate A X) := by
    unfold evaluate ntr
    exact Complex.continuous_re.comp (continuous_const.mul (continuous_id.mul continuous_const).matrix_trace)
  exact ((hu.tendsto _).comp ht).congr fun n => bary_test D _ _

end Endpoint
end Quadratic
end Kpz.ThermalCurrent
