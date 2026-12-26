import Kpz.ThermalOrder.EndField

/-!
# A polarized end spin and a remote part of the Hamiltonian

Because the probe commutes with the field, only the interaction
contributes to its evolution in imaginary time. We localize this
evolution before applying the connected correlation bound. The
estimate is uniform over a bounded interval of inverse temperatures
and requires no assumption on the mean spin.
-/

noncomputable section

open Matrix Finset Filter MeasureTheory Kpz.Lax Kpz.LaxFamily Kpz.Setting Kpz.Singlet
open Kpz.ThermalState Kpz.ThermalTransport
open Kpz.Yangian (One Two Invariant Test)
open Kpz.ThermalState.Block (sumSpin)
open scoped Matrix.Norms.L2Operator Topology

namespace Kpz.ThermalOrder

variable {d n : ℕ} [NeZero d] {η : Bond d} {β : ℝ} {ψ p q : One d}


namespace Boundary

private lemma approximate {r : ℕ} {s u : ℝ} (hψ : Admissible η ψ) (hq : Commute q ψ)
    (hs : |s| ≤ |β|) (hu : 0 ≤ u) (hu' : u ≤ 1) (hr : r ≤ n) (i : Fin (n+1)) :
    ∃ A : Obs d (n+1), Avoid (fun j => r < (offset i j).natAbs) A ∧
      ‖A‖ ≤ 3*(‖q‖*localityFactor η β) ∧
      ‖imaginary (fieldEnergy η s ψ n) u (loc i q) - A‖ ≤
        ‖q‖ * localityFactor η β * (1/2)^r := by
  let A := imaginary (nearH η i r) (s*u) (loc i q)
  have h₁ : Avoid (fun j => r < (offset i j).natAbs) (nearH η i r) :=
    fun j hj => nearH_away η i hj
  have h₂ : Avoid (fun j => r < (offset i j).natAbs) (loc i q : Obs d (n+1)) :=
    loc_avoid i (by simp [offset]) q
  have ht : |s*u| ≤ |β| := by
    rw [abs_mul,abs_of_nonneg hu]
    exact (mul_le_of_le_one_right (abs_nonneg s) hu').trans hs
  have hΛ := localityFactor_mono η ht
  rw [imaginary_charge hψ hq]
  have hε : ‖imaginary (η.HZ 0 (n+1)) (s*u) (loc i q) - A‖ ≤
      ‖q‖ * localityFactor η β * (1/2)^r :=
    (norm_imaginary_loc_trunc η i (s*u) q hr).trans (by gcongr)
  refine ⟨A,((h₁.boltzmann _).mul h₂).mul (h₁.boltzmann _),?_,hε⟩
  have hp := localityFactor_pos η β
  have hε' := hε.trans (mul_le_of_le_one_right (by positivity)
    (pow_le_one₀ (by norm_num) (by norm_num)))
  have hA := norm_imaginary_loc η i (s*u) q
  have hh := norm_sub_norm_le A (imaginary (η.HZ 0 (n+1)) (s*u) (loc i q))
  rw [norm_sub_rev] at hh
  linarith [mul_le_mul_of_nonneg_left hΛ (norm_nonneg q)]

lemma remote_kubo {r : ℕ} {s C θ : ℝ} (hψ : Admissible η ψ) (hq : Commute q ψ)
    (hs : |s| ≤ |β|) (hr : r ≤ n) (hC : 0 ≤ C) (ht : 1/2 ≤ θ)
    (i : Fin (n+1)) (B : Obs d (n+1))
    (hb : ∀ A : Obs d (n+1), Avoid (fun j => r < (offset i j).natAbs) A →
      ‖connected (fieldEnergy η s ψ n) 1 A B‖ ≤ C * θ^r * ‖A‖ * ‖B‖) :
    ‖kubo (fieldEnergy η s ψ n) 1 (loc i q) (centered (fieldEnergy η s ψ n) 1 B)‖ ≤
      (2+3*C)*(‖q‖*localityFactor η β)*‖B‖*θ^r := by
  let K := fieldEnergy η s ψ n
  have hK := hψ.exponent s n
  have ht' : 0 ≤ θ := (by norm_num : (0:ℝ) ≤ 1/2).trans ht
  have hp := localityFactor_pos η β
  apply kubo_bound
  intro u hu hu'
  obtain ⟨A,hA,hn,he⟩ := approximate hψ hq hs hu hu' hr i
  let X := imaginary K u (loc i q)
  have eq : strip K 1 (loc i q) (centered K 1 B) u = connected K 1 X B := by
    rw [strip,mul_one,centered,Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_one,
      gibbs_sub,gibbs_smul,connected,mul_comm (gibbs K 1 B)]
  rw [eq]
  have h₁ := norm_connected K 1 hK (X-A) B
  rw [connected_sub_left] at h₁
  have h₂ := norm_sub_norm_le (connected K 1 X B) (connected K 1 A B)
  apply (sub_le_iff_le_add.mp (h₂.trans h₁)).trans
  refine (add_le_add (show 2 * ‖X-A‖ * ‖B‖ ≤
      2 * (‖q‖ * localityFactor η β * θ^r) * ‖B‖ from ?_)
    ((hb A hA).trans (show _ ≤ C * θ^r * (3*(‖q‖*localityFactor η β)) * ‖B‖ by
      gcongr))).trans_eq (by ring)
  change ‖X-A‖ ≤ _ at he
  gcongr
  exact he.trans (by gcongr)

lemma bonds_norm (η : Bond d) (S : Finset (Fin n)) :
    ‖∑ j ∈ S, η.bondF 0 (n+1) j.val‖ ≤ n * ‖η.h‖ := by
  apply (norm_sum_le _ _).trans
  refine (sum_le_sum (fun j _ => norm_bond η 0 j.val (n+1))).trans ?_
  rw [sum_const,nsmul_eq_mul]
  have he := card_le_univ S
  rw [Fintype.card_fin] at he
  gcongr

theorem separated_ends (η : Bond d) (q : One d) (β : ℝ) :
    ∃ C θ : ℝ, 0 ≤ C ∧ 0 < θ ∧ θ < 1 ∧
      ∀ {ψ : One d}, Admissible η ψ → Commute q ψ →
      ∀ {s : ℝ}, |s| ≤ |β| → ∀ {n r : ℕ}, 1 ≤ r → ∀ c : Fin (n+1),
      2*r ≤ c.val → c.val+2*r ≤ n →
      let K := fieldEnergy η s ψ n
      ‖kubo K 1 (loc 0 q) (centered K 1 (rightBonds η n c))‖ ≤ C*n*θ^r ∧
      ‖kubo K 1 (loc (Fin.last n) q) (centered K 1 (leftBonds η n c))‖ ≤ C*n*θ^r := by
  obtain ⟨D,κ,hD,hκ,h⟩ := decorrelation_all η β
  let θ := max (1/2) (Real.exp (-κ))
  have ht : 1/2 ≤ θ := le_max_left _ _
  have hp := localityFactor_pos η β
  have ht' : θ < 1 := max_lt (by norm_num)
    ((Real.exp_lt_exp.mpr (neg_lt_zero.mpr hκ)).trans_eq Real.exp_zero)
  have ht₀ : 0 < θ := lt_of_lt_of_le (by norm_num) ht
  refine ⟨(2+3*D)*(‖q‖*localityFactor η β)*‖η.h‖,θ,by positivity,ht₀,ht',?_⟩
  intro ψ hψ hq s hs n r hr c hc hc' K
  have hd : Decorrelated K 1 D κ := h hψ s hs n
  have hx : (2:ℝ)*r ≤ c.val := by exact_mod_cast hc
  have hy : (c.val:ℝ)+2*r ≤ n := by exact_mod_cast hc'
  have hr' : (1:ℝ) ≤ r := by exact_mod_cast hr
  have he {x : ℝ} (hh : (r:ℝ) ≤ x) : Real.exp (-(κ*x)) ≤ θ^r := by
    calc
      _ ≤ Real.exp (r*(-κ)) := Real.exp_le_exp.mpr (by nlinarith)
      _ = Real.exp (-κ)^r := Real.exp_nat_mul _ _
      _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le (le_max_right _ _) r
  have hw (S : Finset (Fin n)) :
      (2+3*D)*(‖q‖*localityFactor η β)*‖∑ j ∈ S, η.bondF 0 (n+1) j.val‖*θ^r ≤
        (2+3*D)*(‖q‖*localityFactor η β)*‖η.h‖*n*θ^r := by
    rw [mul_assoc _ ‖η.h‖,mul_comm ‖η.h‖]
    gcongr
    exact bonds_norm η S
  have hrn : r ≤ n := by omega
  constructor
  · refine (remote_kubo (r:=r) hψ hq hs hrn (zero_le_one.trans hD) ht 0
      (rightBonds η n c) ?_).trans (hw _)
    intro A hA
    have h₁ : Avoid (fun i => (r:ℝ) < (i.val:ℝ)) A := hA.mono fun i hi => by
      have : r < i.val := by exact_mod_cast hi
      simp [offset,this]
    have h₂ : Avoid (fun i => (i.val:ℝ) < c.val) (rightBonds η n c) := by
      apply Avoid.sum
      intro j hj
      have hmem := (mem_filter.mp hj).2
      apply bond_avoid
      · exact_mod_cast hmem
      · exact_mod_cast (show ¬j.val+1 < c.val by omega)
    refine (hd _ _ _ _ (by linarith) h₁ h₂).trans ?_
    have := he (x := c.val-r) (by linarith)
    gcongr
  · refine (remote_kubo (r:=r) hψ hq hs hrn (zero_le_one.trans hD) ht (Fin.last n)
      (leftBonds η n c) ?_).trans (hw _)
    intro A hA
    have h₁ : Avoid (fun i => (i.val:ℝ) < (n:ℝ)-r) A := hA.mono fun i hi => by
      have : i.val+r < n := by exact_mod_cast (lt_sub_iff_add_lt.mp hi)
      simp only [offset,Fin.val_last]
      omega
    have h₂ : Avoid (fun i => (c.val:ℝ) < (i.val:ℝ)) (leftBonds η n c) := by
      apply Avoid.sum
      intro j hj
      have hmem := (mem_filter.mp hj).2
      apply bond_avoid
      · exact_mod_cast (show ¬c.val < j.val by omega)
      · exact_mod_cast (show ¬c.val < j.val+1 by omega)
    refine (hd.reverse (by linarith) h₂ h₁).trans ?_
    have := he (x := n-r-(c.val:ℝ)) (by linarith)
    rw [mul_right_comm _ ‖leftBonds η n c‖ ‖A‖]
    gcongr

end Boundary

end Kpz.ThermalOrder
