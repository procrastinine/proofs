import Kpz.ThermalOrder.EndIdentity
import Kpz.ThermalOrder.ResidualUpper

/-!
# The response at the end of a chain with a field

For a rational bond the correlation of the end spin with the total spin stays away from zero on long chains, at every temperature and in every field that commutes with the spin. It is the average of the static
susceptibilities over the temperatures between infinity and the given one.
-/

noncomputable section
namespace Kpz.ThermalOrder
open Matrix Finset Filter Kpz.Lax Kpz.LaxFamily Kpz.Setting Kpz.Singlet Kpz.ThermalState Kpz.ThermalTransport
open Kpz.Yangian (One Two Invariant Test)
open Kpz.ThermalState.Block (sumSpin)
open scoped Matrix.Norms.L2Operator Topology

variable {d n : ℕ} [NeZero d] {η : Bond d} {ψ q : One d}

section Bounds
variable {K A A' B q' : Obs d (n+1)} {C κ ε δ : ℝ}

theorem Decorrelated.reverse (hd : Decorrelated K 1 C κ) {X Y : Obs d (n+1)} {a b : ℝ} (hab : a < b) (hX : Avoid (fun i => a < (i.val:ℝ)) X) (hY : Avoid (fun i => (i.val:ℝ) < b) Y) :
    ‖connected K 1 Y X‖ ≤ C*Real.exp (-(κ*(b-a)))*‖X‖*‖Y‖ := by
  have h : connected K 1 Y X = connected K 1 X Y := by rw [connected,connected,(commute_real hab hX hY).eq,mul_comm (gibbs K 1 Y)]
  rw [h]
  exact hd X Y a b hab hX hY

/-- Three operators, the first of which has mean zero and is nearly a local operator. -/
theorem far_term (hK : Kᴴ = K) (h₀ : gibbs K 1 A = 0) (hε : ‖A-A'‖ ≤ ε) (h : (Commute q' B ∧ ‖connected K 1 (A'*q') B‖ ≤ δ) ∨ ‖connected K 1 A' (centered K 1 B*q')‖ ≤ δ) :
    ‖gibbs K 1 (A*(centered K 1 B*q'))‖ ≤ 4*ε*‖B‖*‖q'‖+δ := by
  let Y := centered K 1 B*q'
  have hY : ‖Y‖ ≤ 2*‖B‖*‖q'‖ := (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (centered_norm hK B) (norm_nonneg _))
  have hε₀ : 0 ≤ ε := (norm_nonneg _).trans hε
  have h₁ : ‖gibbs K 1 ((A-A')*Y)‖ ≤ ε*(2*‖B‖*‖q'‖) := (norm_gibbs_le K _ 1 hK).trans ((norm_mul_le _ _).trans (mul_le_mul hε hY (norm_nonneg _) hε₀))
  have h₂ : ‖gibbs K 1 (A'*Y)‖ ≤ ε*(2*‖B‖*‖q'‖)+δ := by
    rcases h with ⟨hc,h⟩ | h
    · have e : gibbs K 1 (A'*Y) = connected K 1 (A'*q') B := by
        have e₁ : A'*Y = A'*q'*B-gibbs K 1 B•(A'*q') := by
          simp only [Y,centered,Matrix.sub_mul,Matrix.mul_sub,Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul]
          rw [← hc.eq,Matrix.mul_assoc]
        rw [e₁,gibbs_sub,gibbs_smul,connected,mul_comm (gibbs K 1 B)]
      rw [e]
      have : 0 ≤ ε*(2*‖B‖*‖q'‖) := by positivity
      linarith
    · have e : gibbs K 1 (A'*Y) = connected K 1 A' Y+gibbs K 1 A'*gibbs K 1 Y := by rw [connected,sub_add_cancel]
      have h₃ : ‖gibbs K 1 A'‖ ≤ ε := by
        have : gibbs K 1 A' = -gibbs K 1 (A-A') := by rw [gibbs_sub,h₀,zero_sub,neg_neg]
        rw [this,norm_neg]
        exact (norm_gibbs_le K _ 1 hK).trans hε
      rw [e]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul,add_comm]
      exact add_le_add (mul_le_mul h₃ ((norm_gibbs_le K _ 1 hK).trans hY) (norm_nonneg _) hε₀) h
  have e : A*Y = (A-A')*Y+A'*Y := by rw [Matrix.sub_mul,sub_add_cancel]
  change ‖gibbs K 1 (A*Y)‖ ≤ _
  rw [e,gibbs_add]
  refine (norm_add_le _ _).trans ((add_le_add h₁ h₂).trans_eq (by ring))

end Bounds

/-- A charge that commutes with the field evolves in imaginary time by the interaction alone. -/
theorem imaginary_charge (hψ : Admissible η ψ) (hq : Commute q ψ) (s u : ℝ) (i : Fin (n+1)) : imaginary (fieldEnergy η s ψ n) u (loc i q) = imaginary (η.HZ 0 (n+1)) (s*u) (loc i q) := by
  have h₁ : Commute (s•η.HZ 0 (n+1)) (-∑ i : Fin (n+1), loc i ψ) := ((η.HZ_comm_total hψ.conserved 0 (n+1)).smul_left s).neg_right
  have h₂ : Commute (-∑ j : Fin (n+1), loc j ψ) (loc i q) := (Commute.sum_left _ _ _ fun j _ => by
    by_cases h : j = i
    · subst h
      change loc j ψ*loc j q = loc j q*loc j ψ
      rw [loc_mul_loc,loc_mul_loc,hq.eq]
    · exact loc_comm h _ _).neg_left
  rw [fieldEnergy,sub_eq_add_neg,imaginary_split h₁,imaginary_of_commute _ _ _ h₂]
  simp only [imaginary,weight_scale]
  congr 2
  ring_nf

theorem localityFactor_mono (η : Bond d) {s t : ℝ} (h : |s| ≤ |t|) : localityFactor η s ≤ localityFactor η t := by
  have := correctionBound_mono η h
  unfold correctionBound at this
  linarith

theorem loc_avoid {P : Fin n → Prop} (x : Fin n) (hx : ¬P x) (q : One d) : Avoid P (loc x q) := fun i hi => comm_loc_of_ne (fun h => hx (by first | exact h ▸ hi | exact h.symm ▸ hi)) q

theorem bond_avoid {P : Fin (n+1) → Prop} (η : Bond d) (j : Fin n) (h₁ : ¬P j.castSucc) (h₂ : ¬P j.succ) : Avoid P (η.bondF 0 (n+1) j.val) := fun i hi => by
  refine η.comm_bondF 0 j.val i ?_ ?_
  · intro h
    refine h₁ ?_
    have : i = j.castSucc := Fin.ext (by simp only [Fin.val_castSucc]; omega)
    exact this ▸ hi
  · intro h
    refine h₂ ?_
    have : i = j.succ := Fin.ext (by simp only [Fin.val_succ]; omega)
    exact this ▸ hi

/-- The correlations of an end spin with the total spin and a distant bond are exponentially small, uniformly for the temperatures above a given one. -/
theorem end_terms (hψ : Admissible η ψ) (hq : Commute q ψ) (β : ℝ) (hz : ∀ (s : ℝ) (n : ℕ) (x : Fin (n+1)), gibbs (fieldEnergy η s ψ n) 1 (loc x q) = 0) :
    ∃ C θ : ℝ, 0 ≤ C ∧ 0 < θ ∧ θ < 1 ∧ ∀ s : ℝ, |s| ≤ |β| → ∀ (n r : ℕ) (j : Fin n) (x : Fin (n+1)) (u : ℝ), 0 ≤ u → u ≤ 1 → 1 ≤ r → r ≤ n →
      (3*r ≤ j.val → ‖strip (fieldEnergy η s ψ n) 1 (loc 0 q) (centered (fieldEnergy η s ψ n) 1 (η.bondF 0 (n+1) j.val)*loc x q) u‖ ≤ C*θ^r) ∧
      (j.val+1+3*r ≤ n → ‖strip (fieldEnergy η s ψ n) 1 (loc (Fin.last n) q) (centered (fieldEnergy η s ψ n) 1 (η.bondF 0 (n+1) j.val)*loc x q) u‖ ≤ C*θ^r) := by
  obtain ⟨C₀,κ,hC₀,hκ,hd⟩ := decorrelation_uniform η β hψ
  let Λ := localityFactor η β
  have hΛ : 0 < Λ := localityFactor_pos η β
  let θ := max (1/2) (Real.exp (-κ))
  have hθ : 0 < θ := lt_max_of_lt_left (by norm_num)
  have hθ₁ : θ < 1 := max_lt (by norm_num) ((Real.exp_lt_exp.mpr (neg_lt_zero.mpr hκ)).trans_eq Real.exp_zero)
  let b := ‖η.h‖
  let a := ‖q‖
  have ha : 0 ≤ a := norm_nonneg q
  have hb : 0 ≤ b := norm_nonneg _
  let C := 4*(a*Λ)*b*a+C₀*(3*(a*Λ))*(2*b*a)
  refine ⟨C,θ,by positivity,hθ,hθ₁,fun s hs n r j x u hu hu' hr hrn => ?_⟩
  let K := fieldEnergy η s ψ n
  have hK : Kᴴ = K := hψ.exponent s n
  have hdK : Decorrelated K 1 C₀ κ := hd s hs n
  have hsu : |s*u| ≤ |β| := by
    rw [abs_mul,abs_of_nonneg hu]
    exact (mul_le_of_le_one_right (abs_nonneg s) hu').trans hs
  let B := η.bondF 0 (n+1) j.val
  have hB : ‖B‖ ≤ b := norm_bond η 0 j.val (n+1)
  have hqx (x : Fin (n+1)) : ‖(loc x q : Obs d (n+1))‖ ≤ a := Kpz.Experiment.norm_loc_op_le x q
  have hY : ‖centered K 1 B*loc x q‖ ≤ 2*b*a := (norm_mul_le _ _).trans (mul_le_mul ((centered_norm hK B).trans (mul_le_mul_of_nonneg_left hB (by norm_num))) (hqx x) (norm_nonneg _) (by positivity))
  let A (i : Fin (n+1)) := imaginary (η.HZ 0 (n+1)) (s*u) (loc i q)
  let A' (i : Fin (n+1)) := imaginary (nearH η i r) (s*u) (loc i q)
  have hA (i : Fin (n+1)) : gibbs K 1 (A i) = 0 := by
    simp only [A]
    rw [← imaginary_charge hψ hq,gibbs_imaginary]
    exact hz s n i
  have hΛ' := localityFactor_mono η hsu
  have hAA (i : Fin (n+1)) : ‖A i-A' i‖ ≤ a*Λ*(1/2)^r := (norm_imaginary_loc_trunc η i (s*u) q hrn).trans (by gcongr)
  have hhalf : ((1/2:ℝ))^r ≤ θ^r := pow_le_pow_left₀ (by norm_num) (le_max_left _ _) r
  have hexp {y : ℝ} (hy : r ≤ y) : Real.exp (-(κ*y)) ≤ θ^r := by
    calc _ ≤ Real.exp (r*(-κ)) := Real.exp_le_exp.mpr (by nlinarith)
      _ = Real.exp (-κ)^r := Real.exp_nat_mul _ _
      _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le (le_max_right _ _) r
  have hA' (i : Fin (n+1)) : ‖A' i‖ ≤ 3*(a*Λ) := by
    have h₁ : ‖A i‖ ≤ 2*(a*Λ) := (norm_imaginary_loc η i (s*u) q).trans (by gcongr)
    have h₂ : (1/2:ℝ)^r ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have h₃ := hAA i
    have h₄ : a*Λ*(1/2)^r ≤ a*Λ := mul_le_of_le_one_right (by positivity) h₂
    have h₅ := norm_sub_norm_le (A' i) (A i)
    rw [norm_sub_rev] at h₅
    linarith
  have havoid (i : Fin (n+1)) {P : Fin (n+1) → Prop} (hP : ∀ k, P k → r < (offset i k).natAbs) : Avoid P (A' i) := by
    have h₁ : Avoid P (nearH η i r) := fun k hk => nearH_away η i (hP k hk)
    have h₂ : Avoid P (loc i q : Obs d (n+1)) := loc_avoid i (fun hi => by have := hP i hi; simp [offset] at this) q
    exact ((h₁.boltzmann _).mul h₂).mul (h₁.boltzmann _)
  have hstrip (i : Fin (n+1)) : strip K 1 (loc i q) (centered K 1 B*loc x q) u = gibbs K 1 (A i*(centered K 1 B*loc x q)) := by
    rw [strip,mul_one,imaginary_charge hψ hq]
  have hfin (i : Fin (n+1)) (h : (Commute (loc x q) B ∧ ‖connected K 1 (A' i*loc x q) B‖ ≤ C₀*(3*(a*Λ))*(2*b*a)*θ^r) ∨ ‖connected K 1 (A' i) (centered K 1 B*loc x q)‖ ≤ C₀*(3*(a*Λ))*(2*b*a)*θ^r) :
      ‖strip K 1 (loc i q) (centered K 1 B*loc x q) u‖ ≤ C*θ^r := by
    rw [hstrip]
    refine (far_term hK (hA i) (hAA i) h).trans ?_
    have h₁ : 4*(a*Λ*(1/2)^r)*‖B‖*‖(loc x q : Obs d (n+1))‖ ≤ 4*(a*Λ*θ^r)*b*a := by
      have := hqx x
      gcongr
    refine (add_le_add_left h₁ _).trans_eq ?_
    simp only [C]
    ring
  have hone (X Y : Obs d (n+1)) (y : ℝ) (hy : r ≤ y) (hX : ‖X‖*‖Y‖ ≤ 3*(a*Λ)*(2*b*a)) : C₀*Real.exp (-(κ*y))*‖X‖*‖Y‖ ≤ C₀*(3*(a*Λ))*(2*b*a)*θ^r := by
    calc _ = C₀*(Real.exp (-(κ*y))*(‖X‖*‖Y‖)) := by ring
      _ ≤ C₀*(θ^r*(3*(a*Λ)*(2*b*a))) := by
        have := hexp hy
        gcongr
      _ = _ := by ring
  have hn₁ (i : Fin (n+1)) : ‖A' i*loc x q‖*‖B‖ ≤ 3*(a*Λ)*(2*b*a) := by
    calc _ ≤ 3*(a*Λ)*a*b := mul_le_mul ((norm_mul_le _ _).trans (mul_le_mul (hA' i) (hqx x) (norm_nonneg _) (by positivity))) hB (norm_nonneg _) (by positivity)
      _ ≤ 3*(a*Λ)*a*b*2 := le_mul_of_one_le_right (by positivity) (by norm_num)
      _ = _ := by ring
  have hn₂ (i : Fin (n+1)) : ‖A' i‖*‖centered K 1 B*loc x q‖ ≤ 3*(a*Λ)*(2*b*a) := mul_le_mul (hA' i) hY (norm_nonneg _) (by positivity)
  have hr₀ : (1:ℝ) ≤ r := by exact_mod_cast hr
  have hx₀ : (x.val:ℝ) ≤ n := by exact_mod_cast Nat.lt_succ_iff.mp x.isLt
  refine ⟨fun hj => hfin 0 ?_,fun hj => hfin (Fin.last n) ?_⟩
  · have hj' : (3:ℝ)*r ≤ j.val := by exact_mod_cast hj
    rcases le_or_gt x.val (2*r) with hx | hx
    · left
      have hx' : (x.val:ℝ) ≤ 2*r := by exact_mod_cast hx
      have h₁ : Avoid (fun k : Fin (n+1) => (2*r:ℝ) < (k.val:ℝ)) (A' 0*loc x q) := (havoid 0 fun k hk => by
        have : 2*r < k.val := by exact_mod_cast hk
        simp only [offset,Fin.val_zero]
        omega).mul (loc_avoid (P:=fun k : Fin (n+1) => (2*r:ℝ) < (k.val:ℝ)) x (not_lt.mpr hx') q)
      have h₂ : Avoid (fun k : Fin (n+1) => (k.val:ℝ) < (j.val:ℝ)) B := bond_avoid η j (lt_irrefl _) (by simp only [Fin.val_succ,Nat.cast_add,Nat.cast_one]; linarith)
      refine ⟨?_,(hdK _ _ _ _ (by linarith) h₁ h₂).trans (hone _ _ _ (by linarith) (hn₁ 0))⟩
      exact commute_real (a:=2*r) (by linarith) (loc_avoid (P:=fun k : Fin (n+1) => (2*r:ℝ) < (k.val:ℝ)) x (not_lt.mpr hx') q) h₂
    · right
      have hx' : (2*r:ℝ)+1 ≤ x.val := by exact_mod_cast hx
      have h₁ : Avoid (fun k : Fin (n+1) => (r:ℝ) < (k.val:ℝ)) (A' 0) := havoid 0 fun k hk => by
        have : r < k.val := by exact_mod_cast hk
        simp only [offset,Fin.val_zero]
        omega
      have h₂ : Avoid (fun k : Fin (n+1) => (k.val:ℝ) < 2*r) (centered K 1 B*loc x q) := (Avoid.centered (bond_avoid η j (by simp only [Fin.val_castSucc]; linarith) (by simp only [Fin.val_succ,Nat.cast_add,Nat.cast_one]; linarith)) K 1).mul (loc_avoid x (by linarith) q)
      exact (hdK _ _ _ _ (by linarith) h₁ h₂).trans (hone _ _ _ (by linarith) (hn₂ 0))
  · have hj' : (j.val:ℝ)+1+3*r ≤ n := by exact_mod_cast hj
    rcases le_or_gt n (x.val+2*r) with hx | hx
    · left
      have hx' : (n:ℝ) ≤ x.val+2*r := by exact_mod_cast hx
      have h₁ : Avoid (fun k : Fin (n+1) => (k.val:ℝ) < n-2*r) (A' (Fin.last n)*loc x q) := (havoid _ fun k hk => by
        have : k.val+2*r < n := by exact_mod_cast (by linarith : (k.val:ℝ)+2*r < n)
        simp only [offset,Fin.val_last]
        omega).mul (loc_avoid x (by linarith) q)
      have h₂ : Avoid (fun k : Fin (n+1) => (j.val:ℝ)+1 < (k.val:ℝ)) B := bond_avoid η j (by simp only [Fin.val_castSucc]; linarith) (by simp only [Fin.val_succ,Nat.cast_add,Nat.cast_one]; linarith)
      refine ⟨?_,(hdK.reverse (by linarith) h₂ h₁).trans ?_⟩
      · exact (commute_real (b:=n-2*r) (by linarith) h₂ (loc_avoid x (by linarith) q)).symm
      · exact hone _ _ _ (by linarith) ((mul_comm _ _).trans_le (hn₁ _))
    · right
      have hx' : (x.val:ℝ)+2*r+1 ≤ n := by exact_mod_cast hx
      have h₁ : Avoid (fun k : Fin (n+1) => (k.val:ℝ) < n-r) (A' (Fin.last n)) := havoid _ fun k hk => by
        have : k.val+r < n := by exact_mod_cast (by linarith : (k.val:ℝ)+r < n)
        simp only [offset,Fin.val_last]
        omega
      have h₂ : Avoid (fun k : Fin (n+1) => (n:ℝ)-2*r < (k.val:ℝ)) (centered K 1 B*loc x q) := (Avoid.centered (bond_avoid η j (by simp only [Fin.val_castSucc]; linarith) (by simp only [Fin.val_succ,Nat.cast_add,Nat.cast_one]; linarith)) K 1).mul (loc_avoid x (by linarith) q)
      exact (hdK.reverse (by linarith) h₂ h₁).trans (hone _ _ _ (by linarith) ((mul_comm _ _).trans_le (hn₂ _)))

omit [NeZero d] in
theorem centered_combination {K : Obs d (n+1)} {J : Type*} (S : Finset J) (F : J → Obs d (n+1)) : centered K 1 (∑ j ∈ S, F j) = ∑ j ∈ S, centered K 1 (F j) := by
  simp only [centered,gibbs_sum,Finset.sum_smul,sum_sub_distrib]

/-- The sum of the correlations between an end spin, the total spin and a family of distant bonds. -/
theorem bonds_error {K : Obs d (n+1)} {A : Obs d (n+1)} (S : Finset (Fin n)) {D : ℝ} (hD : 0 ≤ D) (h : ∀ j ∈ S, ∀ (x : Fin (n+1)) (u : ℝ), 0 ≤ u → u ≤ 1 → ‖strip K 1 A (centered K 1 (η.bondF 0 (n+1) j.val)*loc x q) u‖ ≤ D) :
    ‖kubo K 1 A (centered K 1 (∑ j ∈ S, η.bondF 0 (n+1) j.val)*∑ x : Fin (n+1), loc x q)‖ ≤ (n+1)^2*D := by
  refine kubo_bound fun u hu hu' => ?_
  rw [centered_combination,Finset.sum_mul,strip_sum_right]
  have h₁ (j : Fin n) (hj : j ∈ S) : ‖strip K 1 A (centered K 1 (η.bondF 0 (n+1) j.val)*∑ x : Fin (n+1), loc x q) u‖ ≤ (n+1)*D := by
    rw [Finset.mul_sum,strip_sum_right]
    refine (norm_sum_le _ _).trans ((sum_le_sum fun x _ => h j hj x u hu hu').trans_eq ?_)
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    push_cast
    ring
  refine (norm_sum_le _ _).trans ((sum_le_sum h₁).trans ?_)
  rw [sum_const,nsmul_eq_mul]
  have h₂ : (S.card:ℝ) ≤ n+1 := by
    have := card_le_univ S
    rw [Fintype.card_fin] at this
    exact_mod_cast this.trans (Nat.le_succ n)
  calc _ ≤ ((n:ℝ)+1)*((n+1)*D) := mul_le_mul_of_nonneg_right h₂ (by positivity)
    _ = _ := by ring

theorem dualBound_mono (η : Bond d) (q : One d) {s t : ℝ} (h : |s| ≤ |t|) : dualBound η s q ≤ dualBound η t q :=
  mul_le_mul_of_nonneg_left (localityFactor_mono η h) (by positivity)

theorem fieldCoercivity_mono (η : Bond d) (f : One d) (hn : q ≠ 0) {s t : ℝ} (h : |s| ≤ |t|) : fieldCoercivity η t q f ≤ fieldCoercivity η s q f := by
  have h₁ := dualBound_mono η q h
  have h₂ := dualBound_pos η s q hn
  have h₃ := fieldFactor_pos f
  unfold fieldCoercivity
  gcongr

/-- The correlation of a spin with the total spin is bounded, uniformly for the temperatures above a given one. -/
theorem row_bounded (hψ : Admissible η ψ) (β : ℝ) (hz : ∀ (s : ℝ) (n : ℕ) (x : Fin (n+1)), gibbs (fieldEnergy η s ψ n) 1 (loc x q) = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℝ, |s| ≤ |β| → ∀ (n : ℕ) (x : Fin (n+1)), ‖gibbs (fieldEnergy η s ψ n) 1 (loc x q*∑ y : Fin (n+1), loc y q)‖ ≤ C := by
  obtain ⟨C₀,κ,hC₀,hκ,hd⟩ := decorrelation_uniform η β hψ
  obtain ⟨Θ,hΘ,hsum⟩ := decay_sum hκ
  have hC₀' : 0 < C₀ := by linarith
  refine ⟨C₀*‖q‖^2*Θ+1,by positivity,fun s hs n x => ?_⟩
  have hK := hψ.exponent s n
  have hdK : Decorrelated (fieldEnergy η s ψ n) 1 C₀ κ := hd s hs n
  have hqx (x : Fin (n+1)) : ‖(loc x q : Obs d (n+1))‖ ≤ ‖q‖ := Kpz.Experiment.norm_loc_op_le x q
  have hdec (z : ℤ) : decay κ 0 z = Real.exp (-(κ*|(z:ℝ)|)) := by
    unfold decay
    rw [Nat.cast_zero,mul_zero,sub_zero,max_eq_left (abs_nonneg _)]
  have hpair (y : Fin (n+1)) : ‖gibbs (fieldEnergy η s ψ n) 1 (loc x q*loc y q)‖ ≤ C₀*‖q‖^2*decay κ 0 ((x.val:ℤ)-y.val) := by
    have hc : gibbs (fieldEnergy η s ψ n) 1 (loc x q*loc y q) = connected (fieldEnergy η s ψ n) 1 (loc x q) (loc y q) := by rw [connected,hz,zero_mul,sub_zero]
    have hfin (e : ℝ) (he : 0 ≤ e) : C₀*e*‖(loc x q : Obs d (n+1))‖*‖(loc y q : Obs d (n+1))‖ ≤ C₀*‖q‖^2*e := by
      calc _ ≤ C₀*e*‖q‖*‖q‖ := by gcongr; exacts [hqx x,hqx y]
        _ = _ := by ring
    rw [hdec]
    rcases lt_trichotomy x.val y.val with h | h | h
    · have h' : (x.val:ℝ) < y.val := by exact_mod_cast h
      have e : |(((x.val:ℤ)-y.val:ℤ):ℝ)| = y.val-x.val := by push_cast; rw [abs_sub_comm,abs_of_pos (by linarith)]
      rw [e,hc]
      exact (hdK _ _ _ _ h' (loc_avoid (P:=fun i : Fin (n+1) => (x.val:ℝ) < i.val) x (lt_irrefl _) q) (loc_avoid (P:=fun i : Fin (n+1) => (i.val:ℝ) < y.val) y (lt_irrefl _) q)).trans (hfin _ (Real.exp_pos _).le)
    · have e : |(((x.val:ℤ)-y.val:ℤ):ℝ)| = 0 := by rw [h]; simp
      rw [e,mul_zero,neg_zero,Real.exp_zero,mul_one]
      refine (norm_gibbs_le _ _ 1 hK).trans ((norm_mul_le _ _).trans ?_)
      calc _ ≤ ‖q‖*‖q‖ := mul_le_mul (hqx x) (hqx y) (norm_nonneg _) (norm_nonneg _)
        _ ≤ C₀*(‖q‖*‖q‖) := le_mul_of_one_le_left (by positivity) hC₀
        _ = _ := by ring
    · have h' : (y.val:ℝ) < x.val := by exact_mod_cast h
      have e : |(((x.val:ℤ)-y.val:ℤ):ℝ)| = x.val-y.val := by push_cast; rw [abs_of_pos (by linarith)]
      rw [e,hc]
      refine (hdK.reverse h' (loc_avoid (P:=fun i : Fin (n+1) => (y.val:ℝ) < i.val) y (lt_irrefl _) q) (loc_avoid (P:=fun i : Fin (n+1) => (i.val:ℝ) < x.val) x (lt_irrefl _) q)).trans ?_
      refine le_trans (le_of_eq ?_) (hfin _ (Real.exp_pos _).le)
      ring
  rw [Finset.mul_sum,gibbs_sum]
  refine (norm_sum_le _ _).trans ((sum_le_sum fun y _ => hpair y).trans ?_)
  rw [← mul_sum]
  let φ : Fin (n+1) ↪ ℤ := ⟨fun y => (y.val:ℤ),fun a b h => Fin.ext (Int.ofNat.inj h)⟩
  have h₁ : ∑ y : Fin (n+1), decay κ 0 ((x.val:ℤ)-y.val) = ∑ z ∈ univ.map φ, decay κ 0 ((x.val:ℤ)-z) := (sum_map univ φ fun z => decay κ 0 ((x.val:ℤ)-z)).symm
  have h₂ := hsum 0 (univ.map φ) x.val
  rw [← h₁,Nat.cast_zero,zero_add,mul_one] at h₂
  have h₃ : C₀*‖q‖^2*∑ y : Fin (n+1), decay κ 0 ((x.val:ℤ)-y.val) ≤ C₀*‖q‖^2*Θ := mul_le_mul_of_nonneg_left h₂ (by positivity)
  linarith

/-- On every long chain some spin away from the ends has a positive correlation with the total spin, uniformly for the temperatures above a given one. -/
theorem bulk_site (hψ : Admissible η ψ) (hq : qᴴ = q) (ht : trace q = 0) (hn : q ≠ 0) (β : ℝ) (hz : ∀ (s : ℝ) (n : ℕ) (x : Fin (n+1)), gibbs (fieldEnergy η s ψ n) 1 (loc x q) = 0) :
    ∃ a ρ : ℝ, 0 < a ∧ 0 < ρ ∧ ρ ≤ 1 ∧ ∀ s : ℝ, |s| ≤ |β| → ∀ n m : ℕ, (m:ℝ) ≤ ρ*(n+1) →
      ∃ c : Fin (n+1), m ≤ c.val ∧ c.val+m ≤ n ∧ a ≤ (gibbs (fieldEnergy η s ψ n) 1 (loc c q*∑ y : Fin (n+1), loc y q)).re := by
  obtain ⟨C,hC,hrow⟩ := row_bounded hψ β hz
  let a₀ := fieldCoercivity η β q ψ
  have ha₀ : 0 < a₀ := fieldCoercivity_pos η β q ψ hn
  let ρ := min 1 (a₀/(8*C))
  have hρ : ρ*(8*C) ≤ a₀ := by
    calc _ ≤ a₀/(8*C)*(8*C) := mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
      _ = a₀ := by field_simp
  refine ⟨a₀/2,ρ,half_pos ha₀,lt_min one_pos (by positivity),min_le_left _ _,fun s hs n m hm => ?_⟩
  let K := fieldEnergy η s ψ n
  let Q := ∑ y : Fin (n+1), (loc y q : Obs d (n+1))
  have h₁ : a₀*(n+1) ≤ ∑ x : Fin (n+1), (gibbs K 1 (loc x q*Q)).re := by
    have e₁ := field_coercive (β:=s) (n:=n) η q hψ.conserved hψ.herm univ (fun _ => 1) ht hn
    have e₂ : weightedSpin univ q (fun _ : Fin (n+1) => (1:ℂ)) = Q := by simp only [weightedSpin,one_smul,Q]
    have e₃ : gibbs K 1 Q = 0 := by rw [gibbs_sum]; exact sum_eq_zero fun x _ => hz s n x
    have e₄ : centered K 1 Q = Q := by rw [centered,e₃,zero_smul,sub_zero]
    have e₅ : Qᴴ = Q := by simp only [Q,conjTranspose_sum,conjTranspose_loc,hq]
    simp only [e₂] at e₁
    change fieldCoercivity η s q ψ*_ ≤ (gibbs K 1 ((centered K 1 Q)ᴴ*centered K 1 Q)).re at e₁
    rw [e₄,e₅] at e₁
    have e₆ : amplitudeSq univ (fun _ : Fin (n+1) => (1:ℂ)) = n+1 := by simp [amplitudeSq]
    rw [e₆] at e₁
    have e₇ : gibbs K 1 (Q*Q) = ∑ x : Fin (n+1), gibbs K 1 (loc x q*Q) := by
      rw [← gibbs_sum,← Finset.sum_mul]
    rw [e₇,Complex.re_sum] at e₁
    exact (mul_le_mul_of_nonneg_right (fieldCoercivity_mono η ψ hn hs) (by positivity)).trans e₁
  by_contra hcon
  push Not at hcon
  have h₂ (x : Fin (n+1)) : (gibbs K 1 (loc x q*Q)).re ≤ a₀/2+if x.val < m ∨ n < x.val+m then C else 0 := by
    split_ifs with hx
    · have := (Complex.re_le_norm _).trans (hrow s hs n x)
      linarith
    · rw [not_or,not_lt,not_lt] at hx
      have := hcon x hx.1 hx.2
      linarith
  have h₃ : ∑ x : Fin (n+1), (if x.val < m ∨ n < x.val+m then C else 0) ≤ 2*m*C := by
    rw [Fin.sum_univ_eq_sum_range (fun x => if x < m ∨ n < x+m then C else 0),← sum_filter,sum_const,nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ hC.le
    have e₁ : {x ∈ range (n+1) | x < m ∨ n < x+m} ⊆ range m ∪ Ico (n+1-m) (n+1) := by
      intro x hx
      simp only [mem_filter,mem_range,mem_union,mem_Ico] at hx ⊢
      omega
    have e₂ := (card_le_card e₁).trans (card_union_le _ _)
    rw [card_range,Nat.card_Ico] at e₂
    exact_mod_cast (by omega : #{x ∈ range (n+1) | x < m ∨ n < x+m} ≤ 2*m)
  have h₄ : a₀*(n+1) ≤ (n+1)*(a₀/2)+2*m*C := by
    refine h₁.trans ((sum_le_sum fun x _ => h₂ x).trans ?_)
    rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    push_cast
    linarith
  have h₅ : (0:ℝ) < n+1 := by positivity
  have h₆ : 2*m*C ≤ (n+1)*(a₀/4) := by
    calc _ ≤ 2*(ρ*(n+1))*C := by gcongr
      _ = (n+1)*(ρ*(8*C)/4) := by ring
      _ ≤ _ := by gcongr
  nlinarith

/-- A function is at least `b` at the end of the interval if the derivative of its product with the parameter is at least `b`. -/
theorem lower_integral {E E' : ℝ → ℂ} {β b : ℝ} (hE : ∀ t, HasDerivAt E (-E' t) t) (h : ∀ s : ℝ, |s| ≤ |β| → b ≤ (E s).re-s*(E' s).re) : b ≤ (E β).re := by
  let f (v : ℝ) := v*(E (v*β)).re-b*v
  let f' (v : ℝ) := (E (v*β)).re-v*β*(E' (v*β)).re-b
  have hf (v : ℝ) : HasDerivAt f (f' v) v := by
    have h₃ : HasDerivAt (fun v : ℝ => E (v*β)) ((β:ℂ)*-E' (v*β)) v := by
      exact ((hE (v*β)).scomp v ((hasDerivAt_id' v).mul_const β)).congr_deriv (by rw [one_mul,Complex.real_smul])
    have h₄ : HasDerivAt (fun v : ℝ => (E (v*β)).re) (-(β*(E' (v*β)).re)) v := by
      have := Complex.reCLM.hasFDerivAt.comp_hasDerivAt v h₃
      refine this.congr_deriv ?_
      change ((β:ℂ)*-E' (v*β)).re = _
      rw [mul_neg,Complex.neg_re,Complex.re_ofReal_mul]
    refine (((hasDerivAt_id' v).mul h₄).sub ((hasDerivAt_id' v).const_mul b)).congr_deriv ?_
    simp only [f']
    ring
  have hmono : MonotoneOn f (Set.Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) (fun v _ => (hf v).continuousAt.continuousWithinAt) (fun v _ => (hf v).differentiableAt.differentiableWithinAt) fun v hv => ?_
    rw [interior_Icc] at hv
    rw [(hf v).deriv]
    have := h (v*β) (by rw [abs_mul,abs_of_pos hv.1]; exact mul_le_of_le_one_left (abs_nonneg β) hv.2.le)
    simp only [f']
    linarith
  have hfin := hmono (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one) zero_le_one
  simp only [f,zero_mul,mul_zero,sub_zero,one_mul,mul_one] at hfin
  linarith

/-- An exponentially small factor compensates the square of the length. -/
theorem length_small {ρ θ C b : ℝ} (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1) (hθ : 0 < θ) (hθ₁ : θ < 1) (hC : 0 ≤ C) (hb : 0 < b) (B : ℝ) (hB : 0 ≤ B) :
    ∀ᶠ n : ℕ in atTop, ∃ r : ℕ, 1 ≤ r ∧ r ≤ n ∧ 3*(r:ℝ) ≤ ρ*(n+1) ∧ B*(2*((n+1)^2*(C*θ^r))) ≤ b := by
  let r (n : ℕ) := ⌊ρ*(n+1)/3⌋₊
  have hr : Tendsto r atTop atTop := by
    refine tendsto_nat_floor_atTop.comp ?_
    have h₁ : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    exact (h₁.const_mul_atTop (by positivity : 0 < ρ/3)).congr fun n => by ring
  have hsmall : ∀ᶠ m : ℕ in atTop, B*(2*(36/ρ^2*C))*((m:ℝ)^2*θ^m) ≤ b := by
    have h₁ := (tendsto_pow_const_mul_const_pow_of_abs_lt_one 2 (by rwa [abs_of_pos hθ] : |θ| < 1)).const_mul (B*(2*(36/ρ^2*C)))
    rw [mul_zero] at h₁
    exact h₁.eventually_le_const hb
  filter_upwards [hr.eventually hsmall,hr.eventually (eventually_ge_atTop 1)] with n h₁ h₂
  have hn₀ : (0:ℝ) < n+1 := by positivity
  have hr₁ : 3*(r n:ℝ) ≤ ρ*(n+1) := by
    have := Nat.floor_le (show 0 ≤ ρ*(n+1)/3 by positivity)
    change (r n:ℝ) ≤ _ at this
    linarith
  have hr₂ : ρ*(n+1) ≤ 6*(r n) := by
    have := Nat.lt_floor_add_one (ρ*(n+1)/3)
    change _ < (r n:ℝ)+1 at this
    have h₃ : (1:ℝ) ≤ r n := by exact_mod_cast h₂
    linarith
  have hr₃ : r n ≤ n := by
    have h₃ : 3*(r n:ℝ) ≤ n+1 := hr₁.trans (mul_le_of_le_one_left hn₀.le hρ₁)
    have h₄ : 3*r n ≤ n+1 := by exact_mod_cast h₃
    omega
  refine ⟨r n,h₂,hr₃,hr₁,le_trans ?_ h₁⟩
  have h₃ : ((n:ℝ)+1)^2 ≤ 36/ρ^2*(r n:ℝ)^2 := by
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    calc _ = (ρ*(n+1))^2 := by ring
      _ ≤ (6*(r n))^2 := pow_le_pow_left₀ (by positivity) hr₂ 2
      _ = _ := by ring
  calc _ ≤ B*(2*(36/ρ^2*(r n:ℝ)^2*(C*θ^(r n)))) := by gcongr
    _ = _ := by ring

/-- The derivative of the end correlation in the inverse temperature, bounded from below by the correlation at a site in the bulk. -/
theorem end_lower {s a D : ℝ} {n r : ℕ} (hψ : Admissible η ψ) (hc : η.Conserves q) (hqψ : Commute q ψ) {σ : ℝ} (hσ : σ ≠ 0) {Z : Obs d (n+1)}
    (hZ₁ : ∀ j : Fin n, spinDeriv (η.bondF 0 (n+1) j.val) Z = (σ:ℂ)•(loc j.castSucc q-loc j.succ q)) (hZ₂ : Commute Z (∑ i : Fin (n+1), loc i ψ)) (hZ₃ : Commute Z (∑ i : Fin (n+1), loc i q)) (hD : 0 ≤ D)
    (hend : ∀ (j : Fin n) (x : Fin (n+1)) (u : ℝ), 0 ≤ u → u ≤ 1 →
      (3*r ≤ j.val → ‖strip (fieldEnergy η s ψ n) 1 (loc 0 q) (centered (fieldEnergy η s ψ n) 1 (η.bondF 0 (n+1) j.val)*loc x q) u‖ ≤ D) ∧
      (j.val+1+3*r ≤ n → ‖strip (fieldEnergy η s ψ n) 1 (loc (Fin.last n) q) (centered (fieldEnergy η s ψ n) 1 (η.bondF 0 (n+1) j.val)*loc x q) u‖ ≤ D))
    {c : Fin (n+1)} (hc₁ : 3*r ≤ c.val) (hc₂ : c.val+3*r ≤ n) (hc₃ : a ≤ (gibbs (fieldEnergy η s ψ n) 1 (loc c q*∑ y : Fin (n+1), loc y q)).re) (herr : |s| *(2*((n+1)^2*D)) ≤ a/2) :
    a/2 ≤ (gibbs (fieldEnergy η s ψ n) 1 (loc 0 q*∑ y : Fin (n+1), loc y q)).re-s*(connected (fieldEnergy η s ψ n) 1 (η.HZ 0 (n+1)) (loc 0 q*∑ y : Fin (n+1), loc y q)).re := by
  have h := end_derivative (s:=s) hψ hσ hc hqψ hZ₁ hZ₂ hZ₃ c
  simp only at h
  have e₁ := bonds_error (K:=fieldEnergy η s ψ n) (A:=loc 0 q) (q:=q) (η:=η) {j : Fin n | ¬j.val < c} hD fun j hj x u hu hu' => by
    have hj' := (mem_filter.mp hj).2
    exact (hend j x u hu hu').1 (by omega)
  have e₂ := bonds_error (K:=fieldEnergy η s ψ n) (A:=loc (Fin.last n) q) (q:=q) (η:=η) {j : Fin n | j.val < c} hD fun j hj x u hu hu' => by
    have hj' := (mem_filter.mp hj).2
    exact (hend j x u hu hu').2 (by omega)
  set k₁ := kubo (fieldEnergy η s ψ n) 1 (loc 0 q) (centered (fieldEnergy η s ψ n) 1 (rightBonds η n c)*∑ y : Fin (n+1), loc y q) with hk₁
  set k₂ := kubo (fieldEnergy η s ψ n) 1 (loc (Fin.last n) q) (centered (fieldEnergy η s ψ n) 1 (leftBonds η n c)*∑ y : Fin (n+1), loc y q) with hk₂
  change ‖k₁‖ ≤ _ at e₁
  change ‖k₂‖ ≤ _ at e₂
  have e₃ : ‖-(s*k₁+s*k₂)‖ ≤ a/2 := by
    rw [norm_neg]
    refine le_trans ((norm_add_le _ _).trans ?_) herr
    rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs]
    calc _ ≤ |s| *((n+1)^2*D)+|s| *((n+1)^2*D) := add_le_add (mul_le_mul_of_nonneg_left e₁ (abs_nonneg s)) (mul_le_mul_of_nonneg_left e₂ (abs_nonneg s))
      _ = _ := by ring
  have e₄ := (abs_le.mp ((Complex.abs_re_le_norm _).trans e₃)).1
  rw [← h] at e₄
  simp only [Complex.sub_re,Complex.re_ofReal_mul] at e₄
  linarith

/-- **The end response does not vanish.** Every bond changes the operator `Z` of each chain into the difference of its two spins. The spin and the operator commute with the field. -/
theorem field_response (hψ : Admissible η ψ) (hc : η.Conserves q) (hqψ : Commute q ψ) (hq : qᴴ = q) (ht : trace q = 0) (hn : q ≠ 0) (β : ℝ) (hz : ∀ (s : ℝ) (n : ℕ) (x : Fin (n+1)), gibbs (fieldEnergy η s ψ n) 1 (loc x q) = 0) {σ : ℝ} (hσ : σ ≠ 0)
    (hZ : ∀ n : ℕ, ∃ Z : Obs d (n+1), (∀ j : Fin n, spinDeriv (η.bondF 0 (n+1) j.val) Z = (σ:ℂ)•(loc j.castSucc q-loc j.succ q)) ∧ Commute Z (∑ i : Fin (n+1), loc i ψ) ∧ Commute Z (∑ i : Fin (n+1), loc i q)) :
    Responds η β ψ ((σ:ℂ)•loc (0:Fin 1) q) q := by
  obtain ⟨a,ρ,ha,hρ,hρ₁,hsite⟩ := bulk_site hψ hq ht hn β hz
  obtain ⟨C,θ,hC,hθ,hθ₁,hend⟩ := end_terms hψ hqψ β hz
  refine ⟨|σ| *(a/2),mul_pos (abs_pos.mpr hσ) (half_pos ha),?_⟩
  filter_upwards [length_small hρ hρ₁ hθ hθ₁ hC (half_pos ha) |β| (abs_nonneg β)] with n ⟨r,hr₁,hr₂,hr₃,herr⟩
  obtain ⟨Z,hZ₁,hZ₂,hZ₃⟩ := hZ n
  have key := lower_integral (β:=β) (b:=a/2) (fun t => field_derivative hψ (loc 0 q*∑ y : Fin (n+1), loc y q) t) fun s hs => by
    obtain ⟨c,hc₁,hc₂,hc₃⟩ := hsite s hs n (3*r) (by push_cast; exact hr₃)
    exact end_lower hψ hc hqψ hσ hZ₁ hZ₂ hZ₃ (by positivity) (fun j x u hu hu' => hend s hs n r j x u hu hu' hr₁ hr₂) hc₁ hc₂ hc₃ ((mul_le_mul_of_nonneg_right hs (by positivity)).trans herr)
  have hplace : placeAt ((σ:ℂ)•loc (0:Fin 1) q) n 0 = (σ:ℂ)•loc 0 q := by rw [placeAt_smul,place_first]
  rw [hplace,Matrix.smul_mul,gibbs_smul,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (key.trans (Complex.re_le_norm _)) (abs_nonneg σ)

section Lie
variable {N : ℕ} {𝔤 : LieAlg N} {V : Rep 𝔤 (Fin d)} {k : Two d}

/-- Ordered pairs in the direction `v` commute with the rotations about every direction that commutes with `v`. -/
theorem ordered_commutes {p v : Fin N → ℝ} (h : lieBracket 𝔤 p v = 0) (n : ℕ) : Commute (Kpz.Yangian.ordered V (V.act v) n) (∑ i : Fin n, loc i (V.act p)) := by
  let A := V.act p
  let q := V.act v
  let S := ∑ i : Fin n, (loc i A : Obs d n)
  let μ (b e : Fin N) : ℂ := Complex.I*∑ c, (p c:ℂ)*𝔤.f c b e
  have hμ (b e : Fin N) : μ e b = -μ b e := by
    simp only [μ]
    rw [← mul_neg,← sum_neg_distrib]
    congr 1
    exact sum_congr rfl fun c _ => by rw [𝔤.f_anti23 c e b]; push_cast; ring
  have hA (b : Fin N) : adM A (V.T b) = ∑ e, μ b e•V.T e := by
    have h₁ : adM A (V.T b) = ∑ c, (p c:ℂ)•(V.T c*V.T b-V.T b*V.T c) := by
      simp only [A,Rep.act,Kpz.Yangian.ad_apply,Finset.sum_mul,Finset.mul_sum,Matrix.smul_mul,Matrix.mul_smul,smul_sub,sum_sub_distrib]
    rw [h₁]
    simp only [V.comm,μ,Finset.mul_sum,Finset.sum_smul,Finset.smul_sum,smul_smul]
    rw [sum_comm]
    exact sum_congr rfl fun e _ => sum_congr rfl fun c _ => by congr 1; ring
  have hq : adM A q = 0 := by rw [Kpz.Yangian.ad_apply,act_bracket,h,V.act_zero,smul_zero]
  have hAq (b : Fin N) : adM A (adM (V.T b) q) = ∑ e, μ b e•adM (V.T e) q := by
    have h₁ : adM A (adM (V.T b) q) = adM (adM A (V.T b)) q+adM (V.T b) (adM A q) := by
      simp only [Kpz.Yangian.ad_apply]
      noncomm_ring
    rw [h₁,hq,map_zero,add_zero,hA]
    simp only [Kpz.Yangian.ad_apply,Finset.sum_mul,Finset.mul_sum,Matrix.smul_mul,Matrix.mul_smul,smul_sub,sum_sub_distrib]
  have hzero : adM S (Kpz.Yangian.ordered V q n) = 0 := by
    rw [Kpz.Yangian.ordered,map_smul,sum_comm,map_sum]
    refine smul_eq_zero_of_right _ (sum_eq_zero fun y _ => ?_)
    rw [map_sum]
    have h₁ (b : Fin N) : adM S ((∑ x ∈ Iio y, loc x (adM (V.T b) q))*loc y (V.T b)) = ∑ e, μ b e•((∑ x ∈ Iio y, loc x (adM (V.T e) q))*loc y (V.T b))+∑ e, μ b e•((∑ x ∈ Iio y, loc x (adM (V.T b) q))*loc y (V.T e)) := by
      rw [Kpz.Yangian.ad_mul,map_sum]
      simp only [S,total_ad,hA,hAq,loc_sum,loc_smul]
      rw [sum_comm]
      simp only [Finset.sum_mul,Finset.mul_sum,Matrix.smul_mul,Matrix.mul_smul,Finset.smul_sum]
    simp only [h₁,sum_add_distrib]
    rw [sum_comm (f:=fun b e => μ b e•((∑ x ∈ Iio y, loc x (adM (V.T e) q))*loc y (V.T b))),← sum_add_distrib]
    refine sum_eq_zero fun b _ => ?_
    rw [← sum_add_distrib]
    exact sum_eq_zero fun e _ => by rw [hμ b e,neg_smul,neg_add_cancel]
  rw [Kpz.Yangian.ad_apply,sub_eq_zero] at hzero
  exact hzero.symm

/-- The end response of a rational bond does not vanish in any field that commutes with the spin, provided that the spin has mean zero for all temperatures. -/
theorem rational_field_response {σ : ℝ} (he : η.h = toCfg k) (hi : Invariant V k) {y : Fin N → ℝ} (hy : y ≠ 0) (hr : Test V k σ (V.act y)) (hσ : σ ≠ 0) {p v : Fin N → ℝ} (hp : lieBracket 𝔤 p v = 0) (hv : V.act v ≠ 0) (hu : v ∈ unbroken 𝔤 p) (β : ℝ) :
    Responds η β (V.act p) ((σ:ℂ)•loc (0:Fin 1) (V.act v)) (V.act v) := by
  have hcomm : Commute (V.act v) (V.act p) := by
    have h := act_bracket (V:=V) p v
    rw [hp,V.act_zero,smul_zero] at h
    exact (sub_eq_zero.mp h).symm
  refine field_response (act_admissible he hi p) (invariant_conserves he hi v) hcomm (V.act_herm v) (V.trace_act v) hv β (fun s n x => unbroken_mean he hi hu s n x) hσ fun n => ?_
  exact ⟨Kpz.Yangian.ordered V (V.act v) (n+1),fun j => (hr.all hi hy v).bond he hi j,ordered_commutes hp _,ordered_commutes (self_eq_neg.mp (lieBracket_anti v v)) _⟩

end Lie

end Kpz.ThermalOrder
