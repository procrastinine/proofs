import Kpz.ThermalCorrected.OpenInsertion

/-!
# Stability of a pair with one operator fixed at an open end

One operator of the pair acts on the first sites of a chain, and the other
one is a spin. If the spin stays close to the first sites, adding one site
at the far end perturbs this expectation only exponentially. If it does
not, both expectations are already small by clustering. No irreducibility
assumption on the spins is used.
-/

noncomputable section

open Matrix Finset Filter Topology
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
open Kpz.Lax Kpz.LaxFamily Kpz.Setting Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Experiment
open Kpz.Yangian.Periodic Kpz.Yangian.Thermodynamic
namespace Kpz.ThermalState

variable {d m n t : ℕ} [NeZero d] {M β : ℝ} {η : Bond d} {q : One d} {W : ∀ n, Obs d (n+1)}

/-- Operators on the first sites of the chains. They do not change if sites are added at the far end. -/
structure FirstSites (W : ∀ n, Obs d (n+1)) (m : ℕ) : Prop where
  before : ∀ n, m ≤ n → Before (m+1) (W n)
  grow : ∀ n, m ≤ n → padL d 0 (n+2) 0 (n+1) (W n) = W (n+1)

lemma FirstSites.norm (h : FirstSites W m) (hn : m ≤ n) : ‖W n‖ ≤ ‖W m‖ := by
  induction n, hn using Nat.le_induction with
  | base => exact le_rfl
  | succ n hn ih =>
    rw [← h.grow n hn]
    exact (norm_padL_le (by omega) 0 _).trans ih

lemma FirstSites.scaled (c : ℂ) (q : One d) : FirstSites (fun n => c • loc (0 : Fin (n+1)) q) 0 where
  before n _ := by
    have h : Before 1 (loc (0 : Fin (n+1)) q) := by simpa using loc_before (0 : Fin (n+1)) q
    intro i hi a b
    rw [Matrix.smul_mul,Matrix.mul_smul,h i hi a b]
  grow n _ := by
    rw [map_smul,padL_loc (by omega) 0 (0 : Fin (n+1)) (0 : Fin (n+2)) (by simp)]

def edgePair (W : ∀ n, Obs d (n+1)) (q : One d) (i : Fin (n+1)) := W n * loc i q

theorem edgePair_norm (h : FirstSites W m) (hn : m ≤ n) (q : One d) (i : Fin (n+1)) : ‖edgePair W q i‖ ≤ ‖W m‖*‖q‖ :=
  (norm_mul_le _ _).trans (mul_le_mul (h.norm hn) (norm_loc_op_le _ _) (norm_nonneg _) (norm_nonneg _))

/-- The constant of the exponential estimates for the pairs at an end. -/
def Buffer.edgeConstant (B : Buffer M) (W : ∀ n, Obs d (n+1)) (q : One d) (m : ℕ) := (2*B.change+2*B.coeff)*(‖W m‖*‖q‖)

omit [NeZero d] in
lemma Buffer.edgeConstant_nonneg (B : Buffer M) (W : ∀ n, Obs d (n+1)) (q : One d) (m : ℕ) : 0 ≤ B.edgeConstant W q m := by
  have hc := B.coeff_pos
  have hp := B.change_pos
  unfold Buffer.edgeConstant
  positivity

theorem edgePair_decay (B : Buffer M) (hm : correctionBound η β ≤ M) (hz : ZeroSpin η β q) (h : FirstSites W m) (hn : m ≤ n)
    (i : Fin (n+1)) (hg : t = 0 ∨ m+2*t+2 ≤ i.val) :
    ‖gibbs (η.HZ 0 (n+1)) β (edgePair W q i)‖ * B.q^t ≤ B.coeff*(‖W m‖*‖q‖) := by
  have hc := finite_decay η univ B (half_correction hm) (h.before n hn) (loc_after i q) (by omega) (t:=t) (by omega)
  rw [← HZ_all,connected,hz _ i,mul_zero,sub_zero] at hc
  have hh := B.coeff_pos
  refine hc.trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul (h.norm hn) (norm_loc_op_le _ _) (norm_nonneg _) (norm_nonneg _)) hh.le

theorem edgePair_grow (B : Buffer M) (hm : correctionBound η β ≤ M)
    (hz : ZeroSpin η β q) (h : FirstSites W m) (hn : m ≤ n) (i : Fin (n+1)) :
    ‖gibbs (η.HZ 0 (n+1)) β (edgePair W q i) -
      gibbs (η.HZ 0 (n+2)) β (edgePair W q i.castSucc)‖ ≤
      B.q * B.edgeConstant W q m * B.rho^(n-m) := by
  apply B.unweight (B.edgeConstant_nonneg W q m)
  have hc := B.coeff_pos
  have hp := B.change_pos
  obtain ⟨t,ht⟩ : ∃ t, t = (n-m)/64 := ⟨_,rfl⟩
  rw [← ht]
  by_cases hi : t = 0 ∨ m+2*t+2 ≤ i.val
  · have h₁ := edgePair_decay B hm hz h hn i hi
    have h₂ := edgePair_decay B hm hz h (hn.trans n.le_succ) i.castSucc (t:=t) (by simpa using hi)
    refine (mul_le_mul_of_nonneg_right (norm_sub_le _ _) (pow_nonneg B.qpos.le _)).trans ?_
    rw [add_mul]
    refine (add_le_add h₁ h₂).trans ?_
    rw [Buffer.edgeConstant]
    linarith [show 0 ≤ B.change*(‖W m‖*‖q‖) by positivity]
  have hh : 0 + (n+1) ≤ (n+1)+1 := by omega
  have hb : Before (m+2*t+2) (edgePair W q i.castSucc) :=
    ((h.before (n+1) (hn.trans n.le_succ)).weaken (by omega)).mul ((loc_before i.castSucc q).weaken (by simp only [Fin.val_castSucc]; omega))
  have hg : m+2*t+2+3*t+1 ≤ 0+(n+1) := by omega
  have he : padL d 0 (n+2) 0 (n+1) (edgePair W q i) = edgePair W q i.castSucc := by
    rw [edgePair,padL_mul hh,h.grow n hn,padL_loc hh 0 i i.castSucc (by simp)]
    rfl
  rw [← pad_gibbs hh (η.HZ_conjTranspose _ _) _ β, pad_energy _ hh,he,HZ_all]
  refine (restriction_right η univ B hm hb (by omega : 0 < 0+(n+1)) hh hg).trans ?_
  unfold Buffer.edgeConstant
  exact mul_le_mul (by linarith) (edgePair_norm h (hn.trans n.le_succ) q i.castSucc) (norm_nonneg _) (by positivity)

def edgeMatrix (W : ∀ n, Obs d (n+1)) (q : One d) (n : ℕ) := ∑ i : Fin (n+1), edgePair W q i

omit [NeZero d] in
theorem edgeMatrix_value (W : ∀ n, Obs d (n+1)) (q : One d) (n : ℕ) :
    edgeMatrix W q n = W n * ∑ i : Fin (n+1), loc i q := by
  rw [edgeMatrix, Finset.mul_sum]
  rfl

theorem edgeMatrix_norm (h : FirstSites W m) (hn : m ≤ n) (q : One d) :
    ‖edgeMatrix W q n‖ ≤ ‖W m‖*‖q‖ * (n+1:ℝ)^1 := by
  refine (norm_sum_le _ _).trans ((sum_le_sum (fun i _ => edgePair_norm h hn q i)).trans ?_)
  rw [Finset.sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin,
    Nat.cast_add, Nat.cast_one, pow_one, mul_comm]

omit [NeZero d] in
theorem edgeMatrix_herm (hq : qᴴ = q) (hw : (W n)ᴴ = W n) (hs : Commute (W n) (∑ i : Fin (n+1), loc i q)) : (edgeMatrix W q n)ᴴ = edgeMatrix W q n := by
  have h : (∑ i : Fin (n+1), loc i q)ᴴ = ∑ i : Fin (n+1), loc i q := by
    simp only [conjTranspose_sum,conjTranspose_loc,hq]
  rw [edgeMatrix_value,conjTranspose_mul,h,hw,hs.eq]

def edgeProbe (η : Bond d) (β : ℝ) (W : ∀ n, Obs d (n+1)) (q : One d) (n : ℕ) :=
  gibbs (η.HZ 0 (n+1)) β (edgeMatrix W q n)

theorem edgeProbe_grow (B : Buffer M) (hm : correctionBound η β ≤ M)
    (hz : ZeroSpin η β q) (h : FirstSites W m) (hn : m ≤ n) :
    ‖edgeProbe η β W q (n+1) - edgeProbe η β W q n‖ ≤
      B.q * B.edgeConstant W q m * ((n+2:ℝ) * B.rho^(n-m)) := by
  have hp : ‖gibbs (η.HZ 0 (n+2)) β (edgePair W q (Fin.last (n+1)))‖ ≤
      B.q * B.edgeConstant W q m * B.rho^(n-m) := by
    apply B.unweight (B.edgeConstant_nonneg W q m)
    have hc := B.coeff_pos
    have hs := B.change_pos
    refine (edgePair_decay B hm hz h (hn.trans n.le_succ) (Fin.last (n+1))
      (t := (n-m)/64) (by simp only [Fin.val_last]; omega)).trans ?_
    unfold Buffer.edgeConstant
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  let K := B.q * B.edgeConstant W q m * B.rho^(n-m)
  unfold edgeProbe edgeMatrix
  rw [gibbs_sum, gibbs_sum, Fin.sum_univ_castSucc, add_sub_right_comm, ← sum_sub_distrib]
  refine (norm_add_le _ _).trans ((add_le_add
    ((norm_sum_le _ _).trans (sum_le_sum (fun i _ => show _ ≤ K from ?_))) hp).trans ?_)
  · rw [norm_sub_rev]
    exact edgePair_grow B hm hz h hn i
  · rw [Finset.sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin, Nat.cast_add, Nat.cast_one]
    unfold K
    exact le_of_eq (by ring)

/-- Only zero one-point functions and a common interaction bound are
needed for exponential convergence of the end response. -/
theorem edgeProbe_geometric {ι : Type*} {S : Set ι} {V : ι → Bond d} {b : ι → ℝ}
    (B : Buffer M) (hm : ∀ x ∈ S, correctionBound (V x) (b x) ≤ M)
    (hz : ∀ x ∈ S, ZeroSpin (V x) (b x) q) (hw : FirstSites W m) :
    Geometric S (fun n x => (edgeProbe (V x) (b x) W q n).re) := by
  obtain ⟨r,hr,hr'⟩ := exists_between B.rho_lt
  have h₀ := B.rho_pos
  have hp := h₀.trans hr
  have h := tendsto_pow_const_mul_const_pow_of_lt_one 1
    (div_nonneg B.rho_pos.le hp.le) ((div_lt_one hp).mpr hr)
  have hc := B.edgeConstant_nonneg W q m
  have hb := B.qpos
  refine ⟨B.q * B.edgeConstant W q m * (3*(B.rho^m)⁻¹),r,by positivity,hp,hr',?_⟩
  filter_upwards [h.eventually_le_const one_pos,eventually_ge_atTop m] with n hn hnm x hx
  rw [← Complex.sub_re]
  refine (Complex.abs_re_le_norm _).trans ((edgeProbe_grow B (hm x hx) (hz x hx) hw hnm).trans ?_)
  rw [mul_assoc (B.q * _)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [pow_one, div_pow, ← mul_div_assoc, div_le_iff₀ (by positivity), one_mul] at hn
  have h₁ : B.rho^(n-m) = (B.rho^m)⁻¹*B.rho^n := by
    rw [pow_sub₀ _ h₀.ne' hnm,mul_comm]
  have h₂ : (n+2:ℝ)*B.rho^n ≤ 3*r^n := by linarith only [hn, pow_le_pow_left₀ B.rho_pos.le hr.le n]
  calc
    _ = (B.rho^m)⁻¹*((n+2:ℝ)*B.rho^n) := by rw [h₁]; ring
    _ ≤ (B.rho^m)⁻¹*(3*r^n) := mul_le_mul_of_nonneg_left h₂ (by positivity)
    _ = _ := by ring

end Kpz.ThermalState
