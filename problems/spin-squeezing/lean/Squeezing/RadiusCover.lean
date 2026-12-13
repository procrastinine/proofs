module

public import Squeezing.RadiusProject

@[expose] public section

/-!
# Summing localized vectors by projecting onto one reversed spin
-/

noncomputable section
namespace Squeezing.Radius
open ChainOperators SpinTraces OAT HybridCasimir GuardHilbert GraphEnergy
open Conjecture Exchange CollectiveTraces QuarticThermal
open scoped InnerProductSpace

variable {N : ℕ} {A B W : Mat N} {d F K Δ : ℝ} {S : Single}

variable {C D : Fin N → Finset (Fin N)} {m : ℕ}
  {v : Fin N → Space N} {g : Fin N → Fin N → ℝ} {P Q T : ℝ}

/-- Every site belongs to exactly m boxes. Boxes may repeat. -/
def Cover (C : Fin N → Finset (Fin N)) (m : ℕ) : Prop :=
  ∀ j, (Finset.univ.filter fun i => j ∈ C i).card = m

theorem Cover.sum (hc : Cover C m) {G : Type} [AddCommMonoid G] (f : Fin N → G) :
    ∑ i, ∑ j ∈ C i, f j = m • ∑ j, f j := by
  have he (i : Fin N) : ∑ j ∈ C i, f j = ∑ j, if j ∈ C i then f j else 0 := by
    rw [←Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter]
  simp only [he]
  rw [Finset.sum_comm,Finset.smul_sum]
  exact Finset.sum_congr rfl fun j _ => by
    rw [←Finset.sum_filter,Finset.sum_const,hc j]

theorem sum_bound (s : Finset (Fin N)) (u : Fin N → Space N) :
    ‖∑ i ∈ s, u i‖^2 ≤ (s.card:ℝ) * ∑ i, ‖u i‖^2 := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  have hs := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1:ℝ)) (fun i => ‖u i‖)
  simp only [one_mul,one_pow,Finset.sum_const,nsmul_eq_mul,mul_one] at hs
  exact hs.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ s) (fun _ _ _ => sq_nonneg _)) (by positivity))

theorem Cover.sector_far (hc : Cover C m) (hg : ∀ i j, 0 ≤ g i j)
    (hf : ∀ i c, c ∉ D i → ∀ j ∈ C c, ‖occ i (v j)‖ ≤ g i j)
    (ht : ∀ i, ∑ j, g i j ≤ T) (i : Fin N) :
    ‖∑ c ∈ (D i)ᶜ, sector i (∑ j ∈ C c, v j)‖ ≤ m*T := by
  refine (norm_sum_le _ _).trans ?_
  refine le_trans (b:=∑ c ∈ (D i)ᶜ, ∑ j ∈ C c, g i j) ?_ ?_
  · refine Finset.sum_le_sum fun c hc' => ?_
    rw [map_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj => ?_)
    exact (sector_occ _ _).trans (hf i c (Finset.mem_compl.mp hc') j hj)
  refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ (D i)ᶜ)
    (fun c _ _ => Finset.sum_nonneg fun j _ => hg i j)).trans ?_
  rw [hc.sum,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_left (ht i) (by positivity)

theorem Cover.sector_bound (hc : Cover C m) (hd : ∀ i, ((D i).card:ℝ) ≤ Q*m)
    (hg : ∀ i j, 0 ≤ g i j)
    (hf : ∀ i c, c ∉ D i → ∀ j ∈ C c, ‖occ i (v j)‖ ≤ g i j)
    (ht : ∀ i, ∑ j, g i j ≤ T) (i : Fin N) :
    ‖sector i (∑ c, ∑ j ∈ C c, v j)‖^2 ≤
      2*(Q*m) * (∑ c, ‖sector i (∑ j ∈ C c, v j)‖^2) + 2*(m*T)^2 := by
  let u := fun c => sector i (∑ j ∈ C c, v j)
  rw [map_sum,←Finset.sum_add_sum_compl (D i) u]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans (add_sq_le.trans ?_)
  have hn := (sum_bound (D i) u).trans (mul_le_mul_of_nonneg_right
    (hd i) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  have he : ‖∑ c ∈ (D i)ᶜ, u c‖^2 ≤ (m*T)^2 :=
    pow_le_pow_left₀ (norm_nonneg _) (hc.sector_far hg hf ht i) 2
  change _ ≤ 2*(Q*m)*(∑ c, ‖u c‖^2) + 2*(m*T)^2
  linarith only [hn,he]

theorem Cover.bound (hc : Cover C m) (hm : 0 < m) (hd : ∀ i, ((D i).card:ℝ) ≤ Q*m)
    (hg : ∀ i j, 0 ≤ g i j)
    (hf : ∀ i c, c ∉ D i → ∀ j ∈ C c, ‖occ i (v j)‖ ≤ g i j)
    (ht : ∀ i, ∑ j, g i j ≤ T) (h0 : ⟪plusX N,∑ j, v j⟫_ℂ = 0)
    (hbox : ∀ c, ‖∑ j ∈ C c, v j‖ ≤ Real.sqrt m * P)
    (hp : 0 ≤ P) (hq : 1 ≤ Q) (ht' : 0 ≤ T) :
    ‖∑ j, v j‖ ≤ Real.sqrt N * (2 * (Q*P + T)) := by
  have hu := Finset.sum_le_sum (s:=Finset.univ) fun i _ =>
    hc.sector_bound hd hg hf ht i
  let x := fun c => ∑ j ∈ C c, v j
  have hx : ∑ i, ∑ c, ‖sector i (x c)‖^2 ≤ N*(m*P^2) := by
    rw [Finset.sum_comm]
    have hh (c : Fin N) : ∑ i, ‖sector i (x c)‖^2 ≤ m*P^2 := by
      refine (sectors_le _).trans ((pow_le_pow_left₀ (norm_nonneg _) (hbox c) 2).trans_eq ?_)
      rw [mul_pow,Real.sq_sqrt (by positivity)]
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using
      Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hh i)
  have hy : ‖∑ c, x c‖^2 ≤ 2*(Q*m)*(N*(m*P^2)) + N*(2*(m*T)^2) := by
    have hz : ⟪plusX N,∑ c, x c⟫_ℂ = 0 := by
      unfold x
      rw [hc.sum,←Nat.cast_smul_eq_nsmul ℂ,inner_smul_right,h0,mul_zero]
    rw [←sectors_mass,hz,norm_zero,zero_pow (by decide : 2 ≠ 0),add_zero]
    rw [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul] at hu
    have hq' := zero_le_one.trans hq
    exact hu.trans (add_le_add (mul_le_mul_of_nonneg_left hx (by positivity)) le_rfl)
  have hq' := zero_le_one.trans hq
  unfold x at hy
  rw [hc.sum,←Nat.cast_smul_eq_nsmul ℂ,norm_smul,Complex.norm_natCast,mul_pow] at hy
  have hm' : 0 < (m:ℝ)^2 := by positivity
  apply le_of_sq_le_sq _ (by positivity)
  apply le_of_mul_le_mul_left _ hm'
  rw [mul_pow (Real.sqrt (N:ℝ)),Real.sq_sqrt (by positivity)]
  have hk : 2*Q*P^2 + 2*T^2 ≤ (2*(Q*P+T))^2 := by
    have he := mul_le_mul_of_nonneg_right (le_self_pow₀ hq (by decide : 2 ≠ 0)) (sq_nonneg P)
    linarith only [he,sq_nonneg (Q*P),sq_nonneg T,show 0 ≤ Q*P*T by positivity]
  exact hy.trans ((show 2*(Q*m)*(N*(m*P^2)) + N*(2*(m*T)^2) =
    (m:ℝ)^2*(N*(2*Q*P^2 + 2*T^2)) by ring).le.trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hk (by positivity)) hm'.le))

end Squeezing.Radius
