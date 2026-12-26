import Kpz.ThermalOrder.BulkMean
import Kpz.ThermalOrder.RationalBond

/-!
# An identity for the response at the end of a chain

On an open chain of a rational bond the correlation of the end spin with the total spin satisfies an exact identity. Its derivative in the inverse temperature, with a fixed field, equals the correlation of a
spin in the bulk with the total spin up to correlations between an end of the chain and distant bonds.
-/

noncomputable section
namespace Kpz.ThermalOrder
open Matrix Finset Filter MeasureTheory Kpz.Lax Kpz.LaxFamily Kpz.Setting Kpz.Singlet Kpz.ThermalState Kpz.ThermalTransport
open Kpz.Yangian (One Two)
open scoped Matrix.Norms.L2Operator Topology

section Identity
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {K H₁ Z Q q₀ qc qn A B : Matrix ι ι ℂ} {s σ : ℝ}

/-- A commutator identity for an operator that the energy changes only at the two ends of the chain. -/
theorem end_identity (hσ : σ ≠ 0) (hZ : spinDeriv K Z = ((s*σ:ℝ):ℂ)•(q₀-qn)) (h₁ : spinDeriv H₁ Z = (σ:ℂ)•(q₀-qc)) (hQ : Commute Z Q) (a : ℂ) :
    gibbs K 1 ((q₀-qc)*Q) = s*kubo K 1 (q₀-qn) ((H₁-a•1)*Q) := by
  have h := kubo_commutator K Z ((H₁-a•1)*Q) 1
  have e₁ : spinDeriv Z ((H₁-a•1)*Q) = -((σ:ℂ)•((q₀-qc)*Q)) := by
    have e₂ : spinDeriv Z Q = 0 := by rw [spinDeriv,hQ.eq,sub_self,smul_zero]
    have e₃ : spinDeriv Z (H₁-a•1) = -spinDeriv H₁ Z := by
      simp only [spinDeriv,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,Matrix.one_mul]
      rw [← smul_neg]
      congr 1
      abel
    rw [spinDeriv_mul,e₂,e₃,h₁,Matrix.mul_zero,add_zero,Matrix.neg_mul,Matrix.smul_mul]
  rw [e₁,hZ,kubo_smul,gibbs_neg,neg_neg,gibbs_smul,Complex.ofReal_one,one_mul] at h
  push_cast at h
  refine mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hσ) ?_
  linear_combination -h

theorem strip_right (hB : Commute K B) (u : ℝ) : strip K 1 A B u = gibbs K 1 (A*B) := by
  have h (t : ℝ) : Commute (Kpz.ThermalState.weight K t) B := commute_weight K t hB
  rw [strip,imaginary,Matrix.mul_assoc,(h _).eq,← Matrix.mul_assoc,Matrix.mul_assoc (Kpz.ThermalState.weight K _) A B,Matrix.mul_assoc,
    gibbs_cycle K _ _ 1 (commute_weight K _ (Commute.refl K)).symm,Matrix.mul_assoc,weight_mul_neg,Matrix.mul_one]

theorem kubo_right (hB : Commute K B) : kubo K 1 A B = gibbs K 1 (A*B) := by
  unfold kubo
  simp only [strip_right hB,intervalIntegral.integral_const,sub_zero,one_smul]

theorem strip_sum_right {J : Type*} (S : Finset J) (F : J → Matrix ι ι ℂ) (u : ℝ) : strip K 1 A (∑ j ∈ S, F j) u = ∑ j ∈ S, strip K 1 A (F j) u := by
  simp only [strip,Matrix.mul_sum,gibbs_sum]

theorem kubo_bound {C : ℝ} (h : ∀ u : ℝ, 0 ≤ u → u ≤ 1 → ‖strip K 1 A B u‖ ≤ C) : ‖kubo K 1 A B‖ ≤ C := by
  have h₁ := intervalIntegral.norm_integral_le_of_norm_le_const (a:=0) (b:=1) (f:=strip K 1 A B) (C:=C) fun u hu => by
    rw [Set.uIoc_of_le zero_le_one] at hu
    exact h u hu.1.le hu.2
  simpa [kubo] using h₁

theorem kubo_add_left (A' : Matrix ι ι ℂ) : kubo K 1 (A-A') B = kubo K 1 A B-kubo K 1 A' B := by
  unfold kubo
  rw [← intervalIntegral.integral_sub ((continuous_strip K A B 1).intervalIntegrable _ _) ((continuous_strip K A' B 1).intervalIntegrable _ _)]
  refine intervalIntegral.integral_congr fun u _ => ?_
  simp only [strip,imaginary,Matrix.mul_sub,Matrix.sub_mul,gibbs_sub]

theorem kubo_add_right (B' : Matrix ι ι ℂ) : kubo K 1 A (B+B') = kubo K 1 A B+kubo K 1 A B' := by
  unfold kubo
  rw [← intervalIntegral.integral_add ((continuous_strip K A B 1).intervalIntegrable _ _) ((continuous_strip K A B' 1).intervalIntegrable _ _)]
  refine intervalIntegral.integral_congr fun u _ => ?_
  simp only [strip,Matrix.mul_add,gibbs_add]

end Identity

variable {d n : ℕ} [NeZero d] {η : Bond d} {ψ q : One d}

/-- The derivative of a mean in the inverse temperature at a fixed field. -/
theorem field_derivative (hψ : Admissible η ψ) (A : Obs d (n+1)) (s : ℝ) : HasDerivAt (fun t => gibbs (fieldEnergy η t ψ n) 1 A) (-connected (fieldEnergy η s ψ n) 1 (η.HZ 0 (n+1)) A) s := by
  let H := η.HZ 0 (n+1)
  let P := ∑ i : Fin (n+1), loc i ψ
  let E := Kpz.ThermalState.weight (-P) 1
  have hH : Hᴴ = H := η.HZ_conjTranspose 0 (n+1)
  have hHP : Commute H (-P) := (η.HZ_comm_total hψ.conserved 0 (n+1)).neg_right
  have hHE : Commute H E := (commute_weight (-P) 1 hHP.symm).symm
  have hw (t : ℝ) : Kpz.ThermalState.weight (fieldEnergy η t ψ n) 1 = Kpz.ThermalState.weight H t*E := by
    rw [fieldEnergy,sub_eq_add_neg,weight_split (hHP.smul_left t),weight_scale,mul_one]
  have hp (t : ℝ) : partition H t ≠ 0 := partition_ne_zero H t hH
  have hg (t : ℝ) (X : Obs d (n+1)) : gibbs (fieldEnergy η t ψ n) 1 X = gibbs H t (E*X)/gibbs H t E := by
    rw [gibbs,gibbs,gibbs,partition,hw,div_div_div_cancel_right₀ (hp t),Matrix.mul_assoc]
  have hne : gibbs H s E ≠ 0 := by
    rw [gibbs,← hw]
    exact div_ne_zero (partition_ne_zero _ 1 (hψ.exponent s n)) (hp s)
  have h := (hasDerivAt_gibbs H (E*A) s hH).div (hasDerivAt_gibbs H E s hH) hne
  have e : (fun t => gibbs (fieldEnergy η t ψ n) 1 A) = fun t => gibbs H t (E*A)/gibbs H t E := funext fun t => hg t A
  rw [e]
  refine h.congr_deriv ?_
  have e₁ : E*(H*A) = H*(E*A) := by rw [← Matrix.mul_assoc,← hHE.eq,Matrix.mul_assoc]
  rw [connected,connected,connected,hg,hg,hg,e₁,← hHE.eq]
  field_simp
  ring

/-- The bonds of an open chain to the left of the site `c`. -/
def leftBonds (η : Bond d) (n c : ℕ) : Obs d (n+1) := ∑ j : Fin n with j.val < c, η.bondF 0 (n+1) j.val

/-- The other bonds. -/
def rightBonds (η : Bond d) (n c : ℕ) : Obs d (n+1) := ∑ j : Fin n with ¬j.val < c, η.bondF 0 (n+1) j.val

theorem bonds_split (η : Bond d) (n c : ℕ) : η.HZ 0 (n+1) = leftBonds η n c+rightBonds η n c := by
  rw [Kpz.Yangian.HZ_bonds,leftBonds,rightBonds,sum_filter_add_sum_filter_not]

/-- **The response at the end.** The operator `Z` is changed by every bond into the difference of its two spins. The derivative of the correlation of the end spin with the total spin differs from the
correlation at the site `c` by two correlations over long distances. -/
theorem end_weighted (hψ : Admissible η ψ) {Z : Obs d (n+1)} {σ s : ℝ} (hσ : σ ≠ 0) {Q : Obs d (n+1)} (hc : Commute (η.HZ 0 (n+1)) Q) (hq : Commute (fieldEnergy η s ψ n) Q)
    (hZ : ∀ j : Fin n, spinDeriv (η.bondF 0 (n+1) j.val) Z = (σ:ℂ)•(loc j.castSucc q-loc j.succ q)) (hZψ : Commute Z (∑ i : Fin (n+1), loc i ψ)) (hZq : Commute Z Q) (c : Fin (n+1)) :
    let K := fieldEnergy η s ψ n
    gibbs K 1 (loc 0 q*Q)-s*connected K 1 (η.HZ 0 (n+1)) (loc 0 q*Q)-gibbs K 1 (loc c q*Q) =
      -(s*kubo K 1 (loc 0 q) (centered K 1 (rightBonds η n c)*Q)+s*kubo K 1 (loc (Fin.last n) q) (centered K 1 (leftBonds η n c)*Q)) := by
  intro K
  have hK := hψ.stationary s n
  have hsum (S : Finset (Fin n)) : spinDeriv (∑ j ∈ S, η.bondF 0 (n+1) j.val) Z = ∑ j ∈ S, spinDeriv (η.bondF 0 (n+1) j.val) Z := by
    simp only [spinDeriv,Finset.sum_mul,Finset.mul_sum,← Finset.smul_sum,sum_sub_distrib]
  have hleft : spinDeriv (leftBonds η n c) Z = (σ:ℂ)•(loc 0 q-loc c q) := by
    rw [leftBonds,hsum,sum_congr rfl fun j _ => hZ j,← smul_sum]
    congr 1
    let f (x : ℕ) : Obs d (n+1) := spinAt q n x
    have hf (x : Fin (n+1)) : loc x q = f x.val := (spinAt_loc q x).symm
    have h₁ (j : Fin n) : loc j.castSucc q-loc j.succ q = f j.val-f (j.val+1) := by rw [hf,hf]; rfl
    rw [sum_congr rfl fun j _ => h₁ j,sum_filter,Fin.sum_univ_eq_sum_range (fun j => if j < c.val then f j-f (j+1) else 0) n,← sum_filter]
    have h₂ : {j ∈ range n | j < c.val} = range c.val := by
      ext j
      simp only [mem_filter,mem_range]
      omega
    rw [h₂,sum_range_sub',hf,hf]
    rfl
  have hfull : spinDeriv K Z = ((s*σ:ℝ):ℂ)•(loc 0 q-loc (Fin.last n) q) := by
    have h₁ : spinDeriv (η.HZ 0 (n+1)) Z = (σ:ℂ)•(loc 0 q-loc (Fin.last n) q) := by
      rw [Kpz.Yangian.HZ_bonds,hsum,sum_congr rfl fun j _ => hZ j,← smul_sum]
      exact congrArg _ (Kpz.Yangian.spin_telescope fun x => loc x q)
    have h₂ : spinDeriv K Z = (s:ℂ)•spinDeriv (η.HZ 0 (n+1)) Z := by
      simp only [K,fieldEnergy,spinDeriv,Matrix.sub_mul,Matrix.mul_sub,← hZψ.eq,← Complex.coe_smul s,Matrix.smul_mul,Matrix.mul_smul]
      rw [sub_sub_sub_cancel_right,← smul_sub,smul_comm]
    rw [h₂,h₁,smul_smul,Complex.ofReal_mul]
  have h₁ := end_identity (K:=K) hσ hfull hleft hZq (gibbs K 1 (leftBonds η n c))
  change _ = s*kubo K 1 _ (centered K 1 (leftBonds η n c)*Q) at h₁
  have hKQ : Commute K Q := hq
  have hcomm : Commute K (centered K 1 (η.HZ 0 (n+1))*Q) := (hK.commute.sub_right ((Commute.one_right K).smul_right _)).mul_right hKQ
  have h₂ : connected K 1 (η.HZ 0 (n+1)) (loc 0 q*Q) = kubo K 1 (loc 0 q) (centered K 1 (η.HZ 0 (n+1))*Q) := by
    rw [kubo_right hcomm,← gibbs_centered_mul]
    have h₃ : Commute K (centered K 1 (η.HZ 0 (n+1))) := hK.commute.sub_right ((Commute.one_right K).smul_right _)
    have h₄ : Commute (centered K 1 (η.HZ 0 (n+1))) Q := (hc.sub_left ((Commute.one_left Q).smul_left _))
    rw [gibbs_cycle K _ _ 1 h₃,Matrix.mul_assoc,← h₄.eq]
  have h₅ : centered K 1 (η.HZ 0 (n+1))*Q = centered K 1 (leftBonds η n c)*Q+centered K 1 (rightBonds η n c)*Q := by
    rw [bonds_split η n c,← Matrix.add_mul]
    congr 1
    simp only [centered,gibbs_add,add_smul]
    abel
  rw [Matrix.sub_mul,gibbs_sub,kubo_add_left] at h₁
  rw [h₂,h₅,kubo_add_right]
  linear_combination h₁

theorem end_derivative (hψ : Admissible η ψ) {Z : Obs d (n+1)} {σ s : ℝ} (hσ : σ ≠ 0) (hc : η.Conserves q) (hq : Commute q ψ)
    (hZ : ∀ j : Fin n, spinDeriv (η.bondF 0 (n+1) j.val) Z = (σ:ℂ)•(loc j.castSucc q-loc j.succ q)) (hZψ : Commute Z (∑ i : Fin (n+1), loc i ψ)) (hZq : Commute Z (∑ i : Fin (n+1), loc i q)) (c : Fin (n+1)) :
    let K := fieldEnergy η s ψ n
    let Q := ∑ i : Fin (n+1), loc i q
    gibbs K 1 (loc 0 q*Q)-s*connected K 1 (η.HZ 0 (n+1)) (loc 0 q*Q)-gibbs K 1 (loc c q*Q) =
      -(s*kubo K 1 (loc 0 q) (centered K 1 (rightBonds η n c)*Q)+s*kubo K 1 (loc (Fin.last n) q) (centered K 1 (leftBonds η n c)*Q)) := by
  exact end_weighted hψ hσ (η.HZ_comm_total hc 0 (n+1)) (hψ.total hc hq s n) hZ hZψ hZq c

end Kpz.ThermalOrder
