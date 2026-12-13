module

public import Squeezing.ThermalMatch
public import Squeezing.HybridOrder

@[expose] public section


/-! # Pure product energy matching for Kac XY with graph exchange

Edge weights are nonnegative. Self loops, parallel edges, and an arbitrary
finite graph are allowed. Flipping one spin changes the exchange cut by at
most its weighted degree and the mean-field energy by at most κ. A discrete
crossing then matches any low-temperature equilibrium energy to O(1) total
energy when the weighted degrees are uniformly bounded.
-/

noncomputable section
namespace Squeezing.HybridMatch
open scoped BigOperators
variable {Edge : Type*} [Fintype Edge]

/-- True denotes +x, false denotes −x; the first k sites have been flipped. -/
def spins (N k : ℕ) (i : Fin N) : Bool := !(ThermalMatch.prefixSigns N k i)

def polarization (N k : ℕ) : ℝ := ((N:ℝ)-2*k)/N

theorem spin_sum {N k : ℕ} (hk : k≤N) :
    (∑ i, if spins N k i then (1:ℝ) else -1) = (N:ℝ)-2*k := by
  have hl (i : Fin N) :
      (if spins N k i then (1:ℝ) else -1) =
      -(if ThermalMatch.prefixSigns N k i then (1:ℝ) else -1) := by
    unfold spins
    cases ThermalMatch.prefixSigns N k i <;> norm_num
  simp_rw [hl]
  rw [Finset.sum_neg_distrib,ThermalMatch.prefix_sign_sum hk]
  ring

def cut {N : ℕ} (l r : Edge → Fin N) (J : Edge → ℝ) (b : Fin N → Bool) : ℝ :=
  ∑ e, if b (l e) ≠ b (r e) then J e else 0

def degree {N : ℕ} (l r : Edge → Fin N) (J : Edge → ℝ) (k : ℕ) : ℝ :=
  ∑ e, if (l e).val=k ∨ (r e).val=k then J e else 0

def productEnergy {N : ℕ} (l r : Edge → Fin N) (J : Edge → ℝ)
    (κ : ℝ) (b : Fin N → Bool) : ℝ := cut l r J b - κ*N*ThermalMatch.productOrder b

theorem prefix_energy {N k : ℕ} (hN : 0<N) (hk : k≤N)
    (l r : Edge→Fin N) (J : Edge→ℝ) (κ : ℝ) :
    productEnergy l r J κ (spins N k) = cut l r J (spins N k) -
      κ*((((N:ℝ)-2*k)^2)/N+1)/4 := by
  have hn : (N:ℝ)≠0 := by exact_mod_cast hN.ne'
  have hs : (∑ i, if spins N k i then (1:ℝ) else -1) = polarization N k * N := by
    rw [spin_sum hk,polarization,div_mul_cancel₀ _ hn]
  rw [productEnergy,ThermalMatch.product_order_eq hN _ _ hs]
  unfold polarization
  field_simp

private theorem same_spin {N k : ℕ} (i : Fin N) (h : i.val≠k) :
    spins N (k+1) i = spins N k i := by
  have he : (i.val<k+1) = (i.val<k) := propext (by omega)
  simp only [spins,ThermalMatch.prefixSigns,he]

theorem cut_flip {N k : ℕ} (l r : Edge → Fin N) (J : Edge → ℝ)
    (hj : ∀ e, 0≤J e) :
    |cut l r J (spins N (k+1)) - cut l r J (spins N k)| ≤ degree l r J k := by
  classical
  unfold cut degree
  rw [←Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro e _
  by_cases hm : (l e).val=k ∨ (r e).val=k
  · rw [ite_eq_left hm]
    split_ifs <;> simp [abs_of_nonneg (hj e),hj e]
  · rw [ite_eq_right hm,same_spin _ (fun h => hm (Or.inl h)),same_spin _ (fun h => hm (Or.inr h))]
    simp

theorem energy_step {N k : ℕ} (hk : k<N) (l r : Edge→Fin N) (J : Edge→ℝ)
    (hj : ∀ e, 0≤J e) (κ : ℝ) (hκ : 0≤κ) :
    |productEnergy l r J κ (spins N (k+1)) - productEnergy l r J κ (spins N k)| ≤
      degree l r J k + κ := by
  have hN : 0<N := by omega
  have hn : (0:ℝ)<N := by exact_mod_cast hN
  have hkn : (k:ℝ)+1≤N := by exact_mod_cast (Nat.succ_le_of_lt hk)
  rw [prefix_energy hN (by omega),prefix_energy hN (by omega)]
  have he (a b : ℝ) : (a-κ*((((N:ℝ)-2*(k+1))^2)/N+1)/4) -
      (b-κ*((((N:ℝ)-2*k)^2)/N+1)/4) = (a-b)+κ*(((N:ℝ)-2*k-1)/N) := by
    field_simp; ring
  push_cast
  rw [he]
  apply (abs_add_le _ _).trans
  apply add_le_add (cut_flip l r J hj)
  rw [abs_mul,abs_of_nonneg hκ,abs_div,abs_of_pos hn]
  have ha : |(N:ℝ)-2*k-1| ≤ N := by
    rw [abs_le]
    constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) k]
  have hr := (div_le_one hn).2 ha
  exact (mul_le_mul_of_nonneg_left hr hκ).trans_eq (mul_one _)

/-- Discrete intermediate-value estimate. Energies need not be monotone. -/
theorem crossing (f : ℕ→ℝ) (M : ℕ) (E B : ℝ) (h₀ : f 0-E≤B)
    (hM : E≤f M) (hstep : ∀ k<M, f (k+1)-f k≤B) :
    ∃ k≤M, |f k-E| ≤ B := by
  induction M with
  | zero => exact ⟨0,le_rfl,by rw [abs_of_nonneg (sub_nonneg.mpr hM)]; exact h₀⟩
  | succ M ih =>
    by_cases hm : E≤f M
    · obtain ⟨k,hk,hv⟩ := ih hm (fun k hk => hstep k (by omega))
      exact ⟨k,by omega,hv⟩
    · refine ⟨M+1,le_rfl,?_⟩
      rw [abs_of_nonneg (sub_nonneg.mpr hM)]
      linarith [hstep M (by omega)]

private theorem cut_nonneg {N} (l r : Edge→Fin N) (J : Edge→ℝ) (b : Fin N→Bool)
    (hj : ∀ e,0≤J e) : 0≤cut l r J b :=
  Finset.sum_nonneg (fun e _ => by split_ifs <;> simp [hj])

/-- If E lies in the low-temperature energy interval, an explicit prefix of
flipped spins gives a net polarization at least one half and energy error
≤D+κ. The degree bound D can depend on N at finite volume. -/
theorem match_interval {N : ℕ} (h16 : 16≤N) (l r : Edge→Fin N) (J : Edge→ℝ)
    (hj : ∀ e,0≤J e) (κ D E : ℝ) (hκ : 0≤κ) (hD : 0≤D)
    (hdegree : ∀ k<N, degree l r J k ≤ D)
    (hlo : -κ*((N:ℝ)+2)/4 ≤ E)
    (hhi : E ≤ -κ*N/4 + κ*N/8) :
    ∃ (k : ℕ) (p : ℝ), k≤N/4 ∧ 1/2≤p ∧ p≤1 ∧
      (∑ i, if spins N k i then (1:ℝ) else -1)=p*N ∧
      |productEnergy l r J κ (spins N k)-E| ≤ D+κ := by
  let M := N/4
  let f k := productEnergy l r J κ (spins N k)
  have hN : 0<N := by omega
  have hn : (0:ℝ)<N := by exact_mod_cast hN
  have hn16 : 16≤(N:ℝ) := by exact_mod_cast h16
  have hm : M≤N := by dsimp [M]; omega
  have hfour : 4*(M:ℝ)≤N := by exact_mod_cast (show 4*M≤N by dsimp [M]; omega)
  have hrem : (N:ℝ)≤4*M+3 := by exact_mod_cast (show N≤4*M+3 by dsimp [M]; omega)
  have hstart : f 0 = -κ*((N:ℝ)+1)/4 := by
    rw [show f 0 = _ from prefix_energy hN (Nat.zero_le N) l r J κ]
    have hzero : cut l r J (spins N 0) = 0 := by simp [cut,spins,ThermalMatch.prefixSigns]
    rw [hzero]
    push_cast
    field_simp
    ring
  have hend : E ≤ f M := by
    rw [show f M = _ from prefix_energy hN hm l r J κ]
    have hpos : 0≤(N:ℝ)-2*M := by linarith [Nat.cast_nonneg (α:=ℝ) M]
    have hs : (N:ℝ)-2*M≤(5/8)*N := by linarith
    have hsq : ((N:ℝ)-2*M)^2 ≤ ((5/8)*N)^2 := pow_le_pow_left₀ hpos hs 2
    have hs' : ((N:ℝ)-2*M)^2/N ≤ (7/16)*N := by
      apply (div_le_iff₀ hn).2
      nlinarith [sq_nonneg (N:ℝ)]
    have hk := mul_le_mul_of_nonneg_left hs' hκ
    nlinarith [cut_nonneg l r J (spins N M) hj, mul_nonneg hκ (sub_nonneg.mpr hn16)]
  obtain ⟨k,hk,he⟩ := crossing f M E (D+κ)
    (by rw [hstart]; linarith) hend (fun k hk => by
      have hkn : k<N := by omega
      exact (le_abs_self _).trans ((energy_step hkn l r J hj κ hκ).trans
        (add_le_add_left (hdegree k hkn) κ)))
  have hk' : (k:ℝ)≤M := by exact_mod_cast hk
  refine ⟨k,polarization N k,hk,?_,?_,?_,he⟩
  · rw [polarization,le_div_iff₀ hn]
    linarith
  · rw [polarization,div_le_iff₀ hn]
    linarith [Nat.cast_nonneg (α:=ℝ) k]
  · rw [spin_sum (by omega), polarization,div_mul_cancel₀ _ hn.ne']

/-- Substitute the elementary Gibbs energy/entropy bound at a fixed inverse
temperature satisfying βκ≥8 log 2. -/
theorem match_gibbs {N : ℕ} (h16 : 16≤N) (l r : Edge→Fin N) (J : Edge→ℝ)
    (hj : ∀ e,0≤J e) (κ D β E : ℝ) (hκ : 0≤κ) (hD : 0≤D) (hβ : 0<β)
    (hdegree : ∀ k<N, degree l r J k ≤ D)
    (hlowT : 8*Real.log 2 ≤ β*κ)
    (hlo : -κ*((N:ℝ)+2)/4 ≤ E)
    (hhi : E ≤ -κ*N/4 + N*Real.log 2/β) :
    ∃ (k : ℕ) (p : ℝ), k≤N/4 ∧ 1/2≤p ∧ p≤1 ∧
      (∑ i, if spins N k i then (1:ℝ) else -1)=p*N ∧
      |productEnergy l r J κ (spins N k)-E| ≤ D+κ := by
  apply match_interval h16 l r J hj κ D E hκ hD hdegree hlo
  apply hhi.trans
  apply add_le_add_right
  apply (div_le_iff₀ hβ).2
  nlinarith [mul_le_mul_of_nonneg_left hlowT (Nat.cast_nonneg (α:=ℝ) N)]

/-- The coupled-spin Gibbs distribution with arbitrary nonnegative
ferromagnetic exchange multiplet energies has a macroscopically polarized
pure product whose total energy misses the Gibbs mean by at most D+κ. -/
theorem match_thermal_spectrum {N : ℕ} (h16 : 16≤N) (l r : Edge→Fin N) (J : Edge→ℝ)
    (hj : ∀ e,0≤J e) (κ D β : ℝ) (hκ : 0<κ) (hD : 0≤D) (hβ : 0<β)
    (hdegree : ∀ k<N, degree l r J k ≤ D) (hlowT : 8*Real.log 2 ≤ β*κ)
    (e : HybridOrder.Rows N → ℝ) (he : ∀ a,0≤e a)
    (htop : ∀ a,(OATOrder.rows N)[a]=N → e a=0) :
    1/8 ≤ HybridOrder.planarOrder N e κ β ∧
    ∃ (k : ℕ) (p : ℝ), k≤N/4 ∧ 1/2≤p ∧ p≤1 ∧
      (∑ i, if spins N k i then (1:ℝ) else -1)=p*N ∧
      |productEnergy l r J κ (spins N k)-HybridOrder.gibbsEnergy N e κ β| ≤ D+κ := by
  obtain ⟨horder,hl,hu⟩ := HybridOrder.ordered_energy N (by omega) e κ β hκ hβ he htop
  constructor
  · apply le_trans _ horder
    have h := (div_le_iff₀ (mul_pos hβ hκ)).2
      (show Real.log 2 ≤ (1/8)*(β*κ) by linarith)
    linarith
  · exact match_gibbs h16 l r J hj κ D β _ hκ.le hD hβ hdegree hlowT hl hu

end Squeezing.HybridMatch
