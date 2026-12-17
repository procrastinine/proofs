import Kpz.ThermalCurrent.VertexQuadraticPhysical
import Kpz.ThermalCurrent.MarkedCut

/-!
# The Fourier transform of the contribution from full marks

An operator acting on auxiliary matrices appears because the suffix
can visit several copies of the spin representation. Keeping this
operator until after the transform avoids choosing an adjoint copy.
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


open Filter Topology Kpz.Rows.Finite
variable [Nonempty α] {D : ∀ n : ℕ, Joint α d n} {C : ℝ} {δ : ℕ → ℝ}


variable (η : Bond d) (β : ℝ) (R : Gate α d) (Q ρ : Mat α) (O : Insertion d)

variable (μ : Law)

/-- Full marks act on an arbitrary auxiliary output, and include
their respective probability in the stationary law. -/
def complete : Marked Mark (Mat α) where
  right := Mark.endpoint
  L b := (μ.mark b:ℂ) • fullPair η β R Q ρ O b
  absolute := by
    apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      _ (μ.mark_summable.mul_right (‖ρ‖ * O.size Q))
    intro b
    have ho := O.size_nonneg Q
    rw [norm_smul,Complex.norm_of_nonneg (μ.mark_pos _).le]
    refine mul_le_mul_of_nonneg_left
      (ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun X => ?_) (μ.mark_pos _).le
    exact (fullPair_norm η β R Q ρ O b X).trans_eq (mul_assoc ..).symm

theorem decompose (hs : Summable (suffix η β R Q)) (j : ℤ) :
    pairSeries η β μ R Q ρ O j = μ.early (partialPair η β R Q ρ O) j +
      (complete η β R Q ρ O μ).signal (suffix η β R Q) j := by
  have ho := O.size_nonneg Q
  have hp (m : Mark) (n : ℤ) (_ : -(Mark.left m:ℤ) ≤ n) (_ : n < Mark.endpoint m) :
      ‖partialPair η β R Q ρ O m n‖ ≤ ‖ρ‖ * (O.size Q * ‖Q‖) * (Mark.width m:ℝ)^0 := by
    rw [pow_zero,mul_one]
    exact partialPair_norm η β R Q ρ O m n
  have h₁ : Summable (fun m => (μ.mark m:ℂ) * Mark.short (partialPair η β R Q ρ O) m j) :=
    ((μ.short_pairs (by positivity) hp).prod_symm.prod_factor j).of_norm
  let A := complete η β R Q ρ O μ
  have h₂ : Summable (fun m => A.entry (suffix η β R Q) m j) :=
    ((A.pairs hs.norm).prod_symm.prod_factor j).of_norm
  rw [pairSeries,Law.early,Marked.signal,← h₁.tsum_add h₂]
  refine tsum_congr fun m => ?_
  simp only [Mark.short,Marked.entry,A,complete,delayed,_root_.smul_apply,
    smul_eq_mul]
  by_cases hl : j < -(Mark.left m:ℤ)
  · have hr : j < Mark.endpoint m := by unfold Mark.endpoint; omega
    simp [hl,not_le.mpr hl,not_le.mpr hr]
  by_cases hr : j < Mark.endpoint m
  · simp only [hl,hr,not_le.mpr hr,not_lt.mp hl,true_and,ite_false,ite_true,add_zero]
  · simp only [hl,hr,not_lt.mp hr,and_false,ite_false,ite_true,mul_zero,zero_add]

variable {η β R Q ρ μ} {q : One d}

omit [Nonempty α] in
private lemma current_star (hq : qᴴ = q) (b : Mark) :
    ((Insertion.current (η.jcur2 q)).localOp R Q (Mark.left b) (Mark.width b))ᴴ =
      siteHom α _ (padL d 0 (Mark.width b) (Mark.left b) 2 (η.jcur2 q)) := by
  rw [Insertion.localOp,conjTranspose_siteHom,← Kpz.Experiment.pad_adjoint,
    Bond.jcur2_conjTranspose hq]

omit [Nonempty α] in
lemma current_output (hq : qᴴ = q) (b : Mark) (X : Mat α) :
    fullPair η β R Q ρ (.current (η.jcur2 q)) b X =
      localPair η β R ρ (η.jcur2 q) X b := by
  rw [fullPair_apply,current_star hq,← contract_left,← Matrix.mul_assoc,
    aux_site_comm,Matrix.mul_assoc,contract_ntr,ptrA_siteHom_mul]
  rfl

lemma current_fourier (hq : qᴴ = q) (k : ℝ) (X : Mat α) :
    (complete η β R Q ρ (.current (η.jcur2 q)) μ).fourier k X =
      Response.marked η β μ R ρ (η.jcur2 q) k X := by
  let M := complete η β R Q ρ (.current (η.jcur2 q)) μ
  refine (M.fourier_eval k X).unique ?_
  refine (marked_hasSum η β μ R ρ (η.jcur2 q) k X).congr_fun fun b => ?_
  simp only [M,complete,_root_.smul_apply,smul_eq_mul,current_output hq,
    Response.summand]

def currentCost (η : Bond d) (q : One d) (μ : Law) :=
  (2 * ‖η.jcur2 q‖ * (2 * ‖q‖)) * μ.widthMoment 2

lemma short_cost (hc : CurrentSymmetry η q R) (hq : qᴴ = q) (hr : ‖ρ‖ ≤ 2)
    (he : ∀ {j n : ℕ}, j ≤ n →
      ‖prefixRegister R Q n j - auxHom α _ Q‖ ≤ j * (2 * ‖q‖)) (b : Mark)
    (a : ℤ) (_ : -(Mark.left b:ℤ) ≤ a) (ha : a < Mark.endpoint b) :
    ‖partialPair η β R Q ρ (.current (η.jcur2 q)) b a‖ ≤
      2 * ‖η.jcur2 q‖ * (2 * ‖q‖) * (Mark.width b:ℝ)^1 := by
  let O : Insertion d := .current (η.jcur2 q)
  let P := Mark.matrix η β b
  let X := (O.localOp R Q (Mark.left b) (Mark.width b))ᴴ
  let j := ((Mark.left b:ℤ)+1+a).toNat
  have h₀ : contract P (X * auxHom α _ Q) = 0 := by
    rw [contract_right]
    unfold X O P
    rw [current_star hq,contract_site,hc.mark_zero,zero_smul,Matrix.zero_mul]
  have h₁ : ‖X‖ ≤ ‖η.jcur2 q‖ := by
    unfold X
    rw [Matrix.l2_opNorm_conjTranspose]
    exact O.local_bound R Q (Mark.bounds b)
  have hj : j ≤ Mark.width b := by unfold j Mark.width; unfold Mark.endpoint at ha; omega
  let Y := prefixRegister R Q (Mark.width b) j - auxHom α _ Q
  have hy : ‖Y‖ ≤ (Mark.width b:ℝ)*(2 * ‖q‖) :=
    (he hj).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hj) (by positivity))
  have ht : partialMatrix η β R Q O b a = contract P (X * Y) := by
    unfold Y
    rw [Matrix.mul_sub,map_sub,h₀,sub_zero]
    rfl
  change ‖ntr (ρ * partialMatrix η β R Q O b a)‖ ≤ _
  rw [ht]
  refine (trace_bound _).trans ((norm_mul_le ..).trans ?_)
  have hs := (contract_norm (Mark.nonnegative η β b) (Mark.normalized η β b) _).trans
    ((norm_mul_le ..).trans (mul_le_mul h₁ hy (norm_nonneg _) (norm_nonneg _)))
  exact (mul_le_mul hr hs (norm_nonneg _) (by norm_num)).trans_eq (by ring)

end Endpoint
end Quadratic
end Kpz.ThermalCurrent
