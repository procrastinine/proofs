import Kpz.ThermalTransport.ProductBlocks
import Kpz.ThermalTransport.ProjectPairs
import Kpz.ThermalTransport.Squares

/-!
# The norm of a sum at a fixed order of finite differences

Tracial projections in each pair of terms supply the powers counted
by the two-colour sum. Doubling the activity then gives a geometric
bound in the common order of the differences.
-/

noncomputable section
open Matrix Finset Real Kpz.Setting Kpz.Rows Kpz.Lax Kpz.CurrentBound
open Kpz.ThermalState Kpz.ThermalState.Block Kpz.ThermalCurrent.Sparse
open Kpz.LaxFamily Kpz.Yangian
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder InnerProductSpace

namespace Kpz.ThermalTransport.Difference

variable {d n N : ℕ} [NeZero d] {G : LieAlg N} {V : Rep G (Fin d)}
    {P X Y : Obs d n} {C E S T : Finset (Fin n)} {L : List (Finset (Fin n))}
    {q M : ℝ} {l m : ℕ}

def blockNorm (P X : Obs d n) := sqrt (moment X P)

theorem blockNorm_hs (hp : 0 ≤ P) (X : Obs d n) :
    blockNorm P X = sqrt ((Fintype.card (Cfg d n):ℝ)⁻¹) * ‖hsEquiv (X * CFC.sqrt P)‖ := by
  have h : trace (P * (Xᴴ * X)) =
      ⟪hsEquiv (X * CFC.sqrt P),hsEquiv (X * CFC.sqrt P)⟫_ℂ := by
    rw [inner_hsEquiv,Matrix.conjTranspose_mul,← Matrix.mul_assoc _ X (CFC.sqrt P),
      Matrix.trace_mul_cycle _ _ (CFC.sqrt P),
      show (CFC.sqrt P)ᴴ = CFC.sqrt P from IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg P)]
    simp only [← Matrix.mul_assoc,CFC.sqrt_mul_sqrt_self P]
  rw [blockNorm,moment_eq,ntr,h,inner_self_eq_norm_sq_to_K,← Complex.ofReal_natCast,
    ← Complex.ofReal_inv,Complex.re_ofReal_mul,RCLike.ofReal_eq_complex_ofReal,
    ← Complex.ofReal_pow,Complex.ofReal_re,sqrt_mul (by positivity),sqrt_sq (norm_nonneg _)]

theorem blockNorm_add (hp : 0 ≤ P) (X Y : Obs d n) :
    blockNorm P (X + Y) ≤ blockNorm P X + blockNorm P Y := by
  rw [blockNorm_hs hp,Matrix.add_mul,map_add,blockNorm_hs hp,blockNorm_hs hp,← mul_add]
  exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (sqrt_nonneg _)

theorem blockNorm_sum {ι : Type*} (hp : 0 ≤ P) (s : Finset ι) (X : ι → Obs d n) :
    blockNorm P (∑ i ∈ s, X i) ≤ ∑ i ∈ s, blockNorm P (X i) := by
  simp only [blockNorm_hs hp,Finset.sum_mul,map_sum,← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (sqrt_nonneg _)

theorem blockNorm_smul (hp : 0 ≤ P) (z : ℂ) (X : Obs d n) :
    blockNorm P (z • X) = ‖z‖ * blockNorm P X := by
  rw [blockNorm_hs hp,Matrix.smul_mul,map_smul,norm_smul,blockNorm_hs hp,mul_left_comm]

omit [NeZero d] in
theorem marked_gain {a b : ℕ} (h : a+b = gains C S T L) (hs : S.card = m)
    (ht : T.card = m) (hq : 0 ≤ q) :
    M*q^(S.card+a) * (M*q^(T.card+b)) ≤
      (M/2^m)^2 * pairWeight (2*q) C L S T := by
  rw [pairWeight,← h,hs,ht,mul_mul_mul_comm,← pow_add,← sq,
    show m+a+(m+b) = m+m+(a+b) by omega,pow_add q,pow_add (2*q),
    mul_pow 2 q,div_pow,← mul_assoc,← mul_assoc,← mul_assoc,
    show (2:ℝ)^(m+m) = (2^m)^2 by rw [pow_add,sq],div_mul_cancel₀ _ (by positivity)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq (by linarith) _) (by positivity)

theorem marked_pair (hp : 0 ≤ P) (hn : ntr P = 1) (hi : Independent V P l univ L)
    (hcore : ∀ b ∈ L, Disjoint C b → (S ∩ b).card + (T ∩ b).card = 1 → Disjoint E b)
    (hs : S.card = m) (ht : T.card = m)
    (hx : OnSites (E ∪ S) X) (hy : OnSites (E ∪ T) Y)
    (hq : 0 ≤ q) (hM : 0 ≤ M)
    (h₁ : ∀ U ⊆ S, ‖traceSites U X‖ ≤ M*q^(S.card+U.card))
    (h₂ : ∀ U ⊆ T, ‖traceSites U Y‖ ≤ M*q^(T.card+U.card)) :
    ‖ntr (P * (Xᴴ * Y))‖ ≤ (M/2^m)^2 * pairWeight (2*q) C L S T := by
  obtain ⟨U,hu,W,hw,hg,_,he⟩ := paired_projection hi.pairwise hi.factor hcore hx hy
  rw [he]
  refine (state_estimate hp hn _).trans ((norm_mul_le _ _).trans ?_)
  rw [Matrix.l2_opNorm_conjTranspose]
  exact (mul_le_mul (h₁ U hu) (h₂ W hw) (norm_nonneg _) (by positivity)).trans
    (marked_gain hg hs ht hq)

variable {F : Finset (Finset (Fin n))}

omit [NeZero d] in
theorem restricted_pairs (F : Finset (Finset (Fin n))) (C : Finset (Fin n))
    (L : List (Finset (Fin n))) (hq : 0 ≤ q) :
    ∑ S ∈ F, ∑ T ∈ F, pairWeight q C L S T ≤ pairSum q C univ L := by
  have hf : F ⊆ (univ : Finset (Fin n)).powerset :=
    fun _ _ => mem_powerset.mpr (subset_univ _)
  have hw (S T : Finset (Fin n)) : 0 ≤ pairWeight q C L S T := pow_nonneg hq _
  exact (sum_le_sum_of_subset_of_nonneg hf (fun S _ _ => sum_nonneg (fun T _ => hw S T))).trans
    (sum_le_sum fun S _ => sum_le_sum_of_subset_of_nonneg hf (fun T _ _ => hw S T))

theorem marked_order (hp : 0 ≤ P) (hn : ntr P = 1) (hi : Independent V P l univ L)
    (hf : ∀ S ∈ F, S.card = m)
    (hcore : ∀ S ∈ F, ∀ T ∈ F, ∀ b ∈ L, Disjoint C b →
      (S ∩ b).card + (T ∩ b).card = 1 → Disjoint E b)
    (hc : C.card ≤ 3) (h₀ : 1 ≤ n) (hq : 0 ≤ q)
    (ha : activity l (2*q) * sqrt n ≤ 1) (hM : 0 ≤ M)
    (X : Finset (Fin n) → Obs d n) (hx : ∀ S ∈ F, OnSites (E ∪ S) (X S))
    (hx' : ∀ S ∈ F, ∀ U ⊆ S, ‖traceSites U (X S)‖ ≤ M*q^(S.card+U.card)) :
    blockNorm P (∑ S ∈ F, X S) ≤ M / 2^m * sqrt sumConstant := by
  have hq' : 0 ≤ 2*q := by positivity
  have hb := uniform_pairs hc hi.pairwise hi.nonempty
    (fun i => (hi.cover i).mpr (mem_univ _)) hi.size h₀ hq' ha
  rw [blockNorm,moment_eq,← sqrt_sq (show 0 ≤ M / 2^m by positivity),← sqrt_mul (sq_nonneg _)]
  apply sqrt_le_sqrt
  refine le_trans (b := (M/2^m)^2 * (∑ S ∈ F, ∑ T ∈ F, pairWeight (2*q) C L S T))
    ?_ (mul_le_mul_of_nonneg_left ((restricted_pairs F C L hq').trans hb) (sq_nonneg _))
  rw [Matrix.conjTranspose_sum,Finset.sum_mul,Finset.mul_sum,ntr_sum,Complex.re_sum,Finset.mul_sum]
  refine sum_le_sum fun S hS => ?_
  rw [Finset.mul_sum,Finset.mul_sum,ntr_sum,Complex.re_sum,Finset.mul_sum]
  exact sum_le_sum fun T hT =>
    (Complex.re_le_norm _).trans (marked_pair hp hn hi (hcore S hS T hT)
      (hf S hS) (hf T hT) (hx S hS) (hx T hT) hq hM (hx' S hS) (hx' T hT))

end Kpz.ThermalTransport.Difference
