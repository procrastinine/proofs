import Kpz.ThermalOrder.Cuts

/-!
# Products of a current and two charges at all distances

A kernel of three positions is decomposed according to the smallest distance between the positions. The contributions decrease with this distance, because the number of triples with two close positions is small.
-/

noncomputable section
namespace Kpz.ThermalOrder
open Matrix Finset Kpz.ThermalState Kpz.ThermalTransport
open scoped Matrix.Norms.L2Operator

variable {d n : ℕ} [NeZero d] {H₀ H : Obs d (n+1)} {β C κ Λ N b k ν ϑ c₁ : ℝ} {f j : Fin 3 → ℤ → Obs d (n+1)} {ê : ℕ → ℝ} {l m P J J₁ g G q₀ a R : ℕ} {lo hi : ℤ} {t : Fin 3} {X : Finset ℤ} {K : (Fin 3 → ℤ) → ℂ} {x₀ : ℤ}

/-- Sequences of grids for all distances between `q₀` and `q₁`. The error on the coarsest grid is `ê q`. -/
def Supply (H₀ H : Obs d (n+1)) (β C κ : ℝ) (j : Fin 3 → ℤ → Obs d (n+1)) (Λ : ℝ) (ê : ℕ → ℝ) (N : ℝ) (m P J g G q₀ q₁ : ℕ) (lo hi : ℤ) (l : ℕ) (ϑ : ℝ) : Prop :=
  ∀ q, q₀ ≤ q → q ≤ q₁ → ∃ (I : ℕ) (ρ : ℕ → ℕ) (ε : ℕ → ℕ → ℝ), Grids H₀ H β C κ j Λ ε N m P I ρ lo hi l (ê q) ϑ ∧ 100*ρ 0 ≤ q ∧ g ≤ ρ I ∧ ρ I ≤ G ∧ I ≤ J

/-- The configurations that occur in the decomposition of a kernel. -/
def Placements (K : (Fin 3 → ℤ) → ℂ) (g q₁ : ℕ) : Set (ℝ × (Fin 3 → ℝ)) :=
  {q | (0 ≤ q.1 ∧ q.1 ≤ q₁) ∧ (∀ u v, u ≠ v → q.1+q.1+g ≤ |q.2 u-q.2 v|) ∧ ∃ p, K p ≠ 0 ∧ ∀ s, |q.2 s-p s| ≤ q₁}

/-- A power of a number below one, summed. -/
theorem reflected {x y : ℝ} (hx : 0 ≤ x) (hx' : x < 1) (hy : 1 ≤ y*(1-x)) (J : ℕ) : ∑ i ∈ range (J+1), x^(J-i) ≤ y := by
  have h₁ := sum_range_reflect (fun i => x^i) (J+1)
  have h₂ : ∑ i ∈ range (J+1), x^(J-i) = ∑ i ∈ range (J+1), x^i := by
    rw [← h₁]
    exact sum_congr rfl fun i _ => by rw [Nat.add_sub_cancel]
  rw [h₂,geom_sum_eq hx'.ne,div_le_iff_of_neg (by linarith)]
  have : 0 ≤ x^(J+1) := by positivity
  linarith

/-- The exponentially small part. -/
def tiny (C κ N b k : ℝ) (m P J J₁ g q₁ : ℕ) (U : ℝ) : ℝ := (J₁+1)*((J+1)*(192*U^2*(4*k*cellNorm N b m P q₁)*√(2*(C*Real.exp (-(κ*g))))))

/-- **Products of a current and two charges at all distances** beyond `q₀`. -/
theorem shells (hR : Rates H β C κ) (ht : Trio H₀ H β l b t f j) (hS : Supply H₀ H β C κ j Λ ê N m P J g G q₀ (2^J₁*q₀) lo hi l ϑ) (hb : 1 ≤ b) (hq₀ : 0 < q₀) (hK : Tame K k ν x₀ a R q₀) (hν : ν*(2^J₁*q₀:ℕ) ≤ 10*k) (hc₁ : 4 ≤ c₁)
    (hRq : (R:ℝ) ≤ c₁*(2^J₁*q₀:ℕ)) (hqR : 4*(2^J₁*q₀) ≤ R) (hqa : 2^J₁*q₀ ≤ a) (hlo : lo+R+(2^J₁*q₀:ℕ) ≤ x₀) (hhi : x₀+a+R+(2^J₁*q₀:ℕ) ≤ hi) (hX : Icc lo hi ⊆ X)
    (hdecay : ∀ i ≤ J₁, ê (2^i*q₀) ≤ (6/5)^(J₁-i)*ê (2^J₁*q₀)) (hê : 0 ≤ ê (2^J₁*q₀)) {U : ℝ} (hU : 0 ≤ U) (hU₂ : U^2 = 1458*c₁*(a*R*(2^J₁*q₀:ℕ))) (hsmall : U^2*Real.exp (-(κ*g)) ≤ 1) :
    ∃ W F Q : Obs d (n+1), dot H₀ W = ∑ p ∈ Fintype.piFinset fun _ : Fin 3 => X, (K p*cut q₀ p)•triple (fun s => f s (p s))+F-Q ∧
      ((∃ M, Cloud H β (Placements K g (2^J₁*q₀)) M W ∧ M ≤ (J₁+1)*((J+1)*(U^2*(4*k*cellNorm N b m P (2^J₁*q₀))))) ∧ ∃ M, Cloud H β (Placements K g (2^J₁*q₀)) M F ∧ M ≤ (J₁+1)*((J+1)*(U^2*(4*k*cellNorm N b m P (2^J₁*q₀))))) ∧
      deviation H β W ≤ 24320*slotCost C b l^3*U*k*((2^J₁*q₀:ℕ)*(Λ/m))+tiny C κ N b k m P J J₁ g (2^J₁*q₀) U ∧
      deviation H β F ≤ 60800*slotCost C b l^3*U*k*(ê (2^J₁*q₀)+ϑ)+tiny C κ N b k m P J J₁ g (2^J₁*q₀) U ∧
      deviation H β Q ≤ (J₁+1)*(2*C*(l+1)^3*b^3*U*(78*G*k/q₀)) := by
  classical
  have hC := hR.one_le
  have hκ := hR.pos
  have hb₀ : 0 < b := by linarith
  have hk : 0 ≤ k := (norm_nonneg _).trans (hK.norm 0)
  have hν₀ := hK.nonneg
  obtain ⟨hc,-⟩ := slotCost_large (l:=l) hC hb
  let c₀ := slotCost C b l
  have hc₀ : 0 ≤ c₀ := by linarith
  let q₁ := 2^J₁*q₀
  have hq₁ : 0 < q₁ := by positivity
  have hq₁' : (0:ℝ) < q₁ := by exact_mod_cast hq₁
  have hq₀' : (0:ℝ) < q₀ := by exact_mod_cast hq₀
  let piece : ℕ → (Fin 3 → ℤ) → ℂ := fun i => if i < J₁ then band K (2^i*q₀) else fun p => K p*cut q₁ p
  let vol : ℕ → ℝ := fun i => if i < J₁ then volume a (4*(2^i*q₀)) R else volume a R R
  have hpow (i : ℕ) (hi : i ≤ J₁) : 2^i*q₀ ≤ q₁ ∧ q₀ ≤ 2^i*q₀ := ⟨Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hi),Nat.le_mul_of_pos_left _ (by positivity)⟩
  have hvol₀ (i : ℕ) : 0 ≤ vol i := by
    simp only [vol]
    split <;> unfold volume <;> positivity
  have hvol (i : ℕ) (hi : i ≤ J₁) : √(vol i) ≤ U*(3/4)^(J₁-i) := by
    rw [Real.sqrt_le_left (by positivity),mul_pow,hU₂]
    by_cases h : i < J₁
    · simp only [vol,ite_eq_left h]
      unfold volume
      have h₁ : (2:ℝ)^J₁ = 2^i*2^(J₁-i) := by rw [← pow_add]; congr 1; omega
      have h₂ : (1:ℝ) ≤ 2^(J₁-i)*((3/4)^(J₁-i))^2 := by
        rw [← pow_mul,mul_comm (J₁-i) 2,pow_mul,← mul_pow]
        exact one_le_pow₀ (by norm_num)
      push_cast
      rw [h₁]
      have h₃ : 0 ≤ (a:ℝ)*R*(2^i*q₀) := by positivity
      calc _ = 4*(1458*((a:ℝ)*R*(2^i*q₀))) := by ring
        _ ≤ c₁*(1458*((a:ℝ)*R*(2^i*q₀))) := mul_le_mul_of_nonneg_right hc₁ (by positivity)
        _ ≤ c₁*(1458*((a:ℝ)*R*(2^i*q₀)))*(2^(J₁-i)*((3/4)^(J₁-i))^2) := le_mul_of_one_le_right (by positivity) h₂
        _ = _ := by ring
    · simp only [vol,ite_eq_right h]
      rw [show J₁-i = 0 by omega,pow_zero,one_pow,mul_one]
      unfold volume
      have : (0:ℝ) ≤ a*R := by positivity
      calc _ = 1458*((a:ℝ)*R)*R := by ring
        _ ≤ 1458*((a:ℝ)*R)*(c₁*(2^J₁*q₀:ℕ)) := mul_le_mul_of_nonneg_left hRq (by positivity)
        _ = _ := by ring
  have hvol₂ (i : ℕ) (hi : i ≤ J₁) : √(vol i) ≤ U := (hvol i hi).trans (mul_le_of_le_one_right hU (pow_le_one₀ (by norm_num) (by norm_num)))
  have hvol₃ (i : ℕ) (hi : i ≤ J₁) : vol i ≤ U^2 := (Real.sqrt_le_left hU).mp (hvol₂ i hi)
  have hslope (i : ℕ) (hi : i ≤ J₁) : (2*ν+6*k*((2^i*q₀:ℕ):ℝ)⁻¹)*(2^i*q₀:ℕ) ≤ 26*k := by
    have h₁ : ((2^i*q₀:ℕ):ℝ) ≤ (2^J₁*q₀:ℕ) := by exact_mod_cast (hpow i hi).1
    have h₂ : (0:ℝ) < (2^i*q₀:ℕ) := by exact_mod_cast hq₀.trans_le (hpow i hi).2
    have h₃ := mul_le_mul_of_nonneg_left h₁ hν₀
    calc _ = 2*(ν*(2^i*q₀:ℕ))+6*k*(((2^i*q₀:ℕ):ℝ)⁻¹*(2^i*q₀:ℕ)) := by ring
      _ = 2*(ν*(2^i*q₀:ℕ))+6*k := by rw [inv_mul_cancel₀ h₂.ne',mul_one]
      _ ≤ _ := by linarith
  let Nc := cellNorm N b m P q₁
  have hex (i : ℕ) : ∃ W F Q : Obs d (n+1), i ≤ J₁ → dot H₀ W = ∑ p ∈ Fintype.piFinset fun _ : Fin 3 => X, piece i p•triple (fun s => f s (p s))+F-Q ∧
      ((∃ M, Cloud H β (Placements K g q₁) M W ∧ M ≤ (J+1)*(U^2*(4*k*Nc))) ∧ ∃ M, Cloud H β (Placements K g q₁) M F ∧ M ≤ (J+1)*(U^2*(4*k*Nc))) ∧
      deviation H β W ≤ 6080*c₀^3*√(vol i)*k*(q₁*(Λ/m))+(J+1)*(192*U^2*(4*k*Nc)*√(2*(C*Real.exp (-(κ*g))))) ∧
      deviation H β F ≤ 6080*c₀^3*√(vol i)*k*(ê (2^i*q₀)+ϑ)+(J+1)*(192*U^2*(4*k*Nc)*√(2*(C*Real.exp (-(κ*g))))) ∧
      deviation H β Q ≤ 2*C*(l+1)^3*b^3*U*(78*G*k/q₀) := by
    by_cases hi : i ≤ J₁
    · obtain ⟨hp₁,hp₂⟩ := hpow i hi
      obtain ⟨I,ρ,ε,hG,hρ₀,hg,hρG,hIJ⟩ := hS _ hp₂ hp₁
      have hi' : (0:ℝ) < (2^i*q₀:ℕ) := by exact_mod_cast hq₀.trans_le hp₂
      have hΛ := (hG.levels 0 (Nat.zero_le I) t).one_le
      have hm₀ : (0:ℝ) < m := by linarith [hG.factor]
      have hρ₁ : (100:ℝ)*ρ 0 ≤ (2^i*q₀:ℕ) := by exact_mod_cast hρ₀
      have hρ₃ : 3*(ρ 0:ℤ) ≤ ((2^J₁*q₀:ℕ):ℤ) := by
        have : 3*ρ 0 ≤ 2^J₁*q₀ := by
          change 3*ρ 0 ≤ q₁
          omega
        exact_mod_cast this
      have hρq : (ρ 0:ℝ) ≤ q₁ := by exact_mod_cast (by omega : ρ 0 ≤ q₁)
      have hN₀ : 0 ≤ cellNorm N b m P (ρ 0) := ((hG.levels 0 (Nat.zero_le I) t).positive (l:=l) hR hb₀.le).2
      have hN₁ : cellNorm N b m P (ρ 0) ≤ Nc := by
        have := (hG.levels 0 (Nat.zero_le I) t).norm
        simp only [Nc]
        unfold cellNorm slotNorm
        gcongr
      have hN₂ : 0 ≤ Nc := hN₀.trans hN₁
      have hν₁ : 3*ρ 0*(2*ν+6*k*((2^i*q₀:ℕ):ℝ)⁻¹) ≤ k := by
        have h₁ := hslope i hi
        have h₂ : 0 ≤ 2*ν+6*k*((2^i*q₀:ℕ):ℝ)⁻¹ := by positivity
        have h₃ := mul_le_mul_of_nonneg_right hρ₁ h₂
        linarith
      have hgI : Real.exp (-(κ*ρ I)) ≤ Real.exp (-(κ*g)) := Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left (by exact_mod_cast hg) hκ.le))
      have hIJ' : (I:ℝ)+1 ≤ J+1 := by have : (I:ℝ) ≤ J := by exact_mod_cast hIJ
                                      linarith
      have hsm : vol i*Real.exp (-(κ*ρ I)) ≤ 1 := (mul_le_mul (hvol₃ i hi) hgI (Real.exp_pos _).le (sq_nonneg U)).trans hsmall
      have hrest : rest C κ N b k m P I ρ (vol i) ≤ (J+1)*(192*U^2*(4*k*Nc)*√(2*(C*Real.exp (-(κ*g))))) := by
        unfold rest
        have := hvol₃ i hi
        have := hvol₀ i
        gcongr
      have hM : (I+1)*(vol i*(4*k*cellNorm N b m P (ρ 0))) ≤ (J+1)*(U^2*(4*k*Nc)) := by
        have := hvol₃ i hi
        have := hvol₀ i
        gcongr
      have fin {W F Q : Obs d (n+1)} {K' : (Fin 3 → ℤ) → ℂ} (hK' : ∀ p, K' p ≠ 0 → K p ≠ 0) (e₁ : dot H₀ W = ∑ p ∈ Fintype.piFinset fun _ : Fin 3 => X, K' p•triple (fun s => f s (p s))+F-Q)
          (e₂ : (∃ M, Cloud H β (Around K' ρ I) M W ∧ M ≤ (I+1)*(vol i*(4*k*cellNorm N b m P (ρ 0)))) ∧ ∃ M, Cloud H β (Around K' ρ I) M F ∧ M ≤ (I+1)*(vol i*(4*k*cellNorm N b m P (ρ 0))))
          (e₃ : deviation H β W ≤ 6080*slotCost C b l^3*√(vol i)*k*(ρ 0*(Λ/m))+rest C κ N b k m P I ρ (vol i)) (e₄ : deviation H β F ≤ 6080*slotCost C b l^3*√(vol i)*k*(ê (2^i*q₀)+ϑ)+rest C κ N b k m P I ρ (vol i))
          (e₅ : deviation H β Q ≤ 2*C*(l+1)^3*b^3*√(vol i)*(3*ρ I*(2*ν+6*k*((2^i*q₀:ℕ):ℝ)⁻¹))) : dot H₀ W = ∑ p ∈ Fintype.piFinset fun _ : Fin 3 => X, K' p•triple (fun s => f s (p s))+F-Q ∧
          ((∃ M, Cloud H β (Placements K g q₁) M W ∧ M ≤ (J+1)*(U^2*(4*k*Nc))) ∧ ∃ M, Cloud H β (Placements K g q₁) M F ∧ M ≤ (J+1)*(U^2*(4*k*Nc))) ∧
          deviation H β W ≤ 6080*c₀^3*√(vol i)*k*(q₁*(Λ/m))+(J+1)*(192*U^2*(4*k*Nc)*√(2*(C*Real.exp (-(κ*g))))) ∧
          deviation H β F ≤ 6080*c₀^3*√(vol i)*k*(ê (2^i*q₀)+ϑ)+(J+1)*(192*U^2*(4*k*Nc)*√(2*(C*Real.exp (-(κ*g))))) ∧
          deviation H β Q ≤ 2*C*(l+1)^3*b^3*U*(78*G*k/q₀) := by
        have hsub : Around K' ρ I ⊆ Placements K g q₁ := by
          rintro q ⟨⟨h₁,h₂⟩,h₃,p,hp,h₄⟩
          have h₅ : (g:ℝ) ≤ ρ I := by exact_mod_cast hg
          have h₆ : (2:ℝ)*ρ 0 ≤ q₁ := by exact_mod_cast (by omega : 2*ρ 0 ≤ q₁)
          exact ⟨⟨h₁,h₂.trans h₆⟩,fun u v huv => by linarith [h₃ u v huv],p,hK' p hp,fun s => (h₄ s).trans hρq⟩
        refine ⟨e₁,⟨?_,?_⟩,e₃.trans (add_le_add ?_ hrest),e₄.trans (add_le_add_right hrest _),e₅.trans ?_⟩
        · obtain ⟨M,h₁,h₂⟩ := e₂.1
          exact ⟨M,h₁.subset hsub,h₂.trans hM⟩
        · obtain ⟨M,h₁,h₂⟩ := e₂.2
          exact ⟨M,h₁.subset hsub,h₂.trans hM⟩
        · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hρq (by positivity)) (by positivity)
        · have h₁ : 3*ρ I*(2*ν+6*k*((2^i*q₀:ℕ):ℝ)⁻¹) ≤ 78*G*k/q₀ := by
            have h₂ : 2*ν+6*k*((2^i*q₀:ℕ):ℝ)⁻¹ ≤ 26*k/q₀ := by
              refine ((le_div_iff₀ hi').mpr (hslope i hi)).trans ?_
              exact div_le_div_of_nonneg_left (by positivity) hq₀' (by exact_mod_cast hp₂)
            have h₃ : (ρ I:ℝ) ≤ G := by exact_mod_cast hρG
            calc _ ≤ 3*G*(26*k/q₀) := mul_le_mul (mul_le_mul_of_nonneg_left h₃ (by norm_num)) h₂ (by positivity) (by positivity)
              _ = _ := by ring
          have h₂ := hvol₂ i hi
          gcongr
      by_cases h : i < J₁
      · have hs : 4*(2^i*q₀) ≤ R := by omega
        have hsm' : volume a (4*(2^i*q₀)) R*Real.exp (-(κ*ρ I)) ≤ 1 := by simpa only [vol,ite_eq_left h] using hsm
        obtain ⟨W,F,Q,e₁,e₂,e₃,e₄,e₅⟩ := nested (X:=X) hR ht hG hb (hK.band hq₀ hp₂) (by omega) (by omega) hs (hp₁.trans hqa) hν₁ (by linarith) (by linarith) hX hsm'
        refine ⟨W,F,Q,fun _ => ?_⟩
        have hv : vol i = volume a (4*(2^i*q₀)) R := ite_eq_left h
        have hpc : piece i = band K (2^i*q₀) := ite_eq_left h
        rw [← hv] at e₂ e₃ e₄ e₅
        rw [hpc]
        exact fin (fun p hp h₀ => hp (by rw [band,h₀,zero_mul,zero_mul,sub_zero])) e₁ e₂ e₃ e₄ e₅
      · obtain rfl : i = J₁ := by omega
        have hv : vol i = volume a R R := ite_eq_right h
        have hpc : piece i = fun p => K p*cut q₁ p := ite_eq_right h
        have hsm' : volume a R R*Real.exp (-(κ*ρ I)) ≤ 1 := by rw [← hv]; exact hsm
        obtain ⟨W,F,Q,e₁,e₂,e₃,e₄,e₅⟩ := nested (X:=X) hR ht hG hb (hK.top hq₀ hp₂) (by omega) (by omega) le_rfl hqa hν₁ (by linarith) (by linarith) hX hsm'
        refine ⟨W,F,Q,fun _ => ?_⟩
        rw [← hv] at e₂ e₃ e₄ e₅
        rw [hpc]
        exact fin (fun p hp => left_ne_zero_of_mul hp) e₁ e₂ e₃ e₄ e₅
    · exact ⟨0,0,0,fun h => (hi h).elim⟩
  choose W F Q hW using hex
  have hmem {i : ℕ} (hi : i ∈ range (J₁+1)) : i ≤ J₁ := Nat.lt_succ_iff.mp (mem_range.mp hi)
  let τ := (J+1)*(192*U^2*(4*k*Nc)*√(2*(C*Real.exp (-(κ*g)))))
  have hclouds {Z : ℕ → Obs d (n+1)} (hZ : ∀ i ≤ J₁, ∃ M, Cloud H β (Placements K g q₁) M (Z i) ∧ M ≤ (J+1)*(U^2*(4*k*Nc))) : ∃ M, Cloud H β (Placements K g q₁) M (∑ i ∈ range (J₁+1), Z i) ∧ M ≤ (J₁+1)*((J+1)*(U^2*(4*k*Nc))) := by
    refine ⟨_,Cloud.sum (N:=fun _ => (J+1)*(U^2*(4*k*Nc))) _ fun i hi => ?_,le_of_eq ?_⟩
    · obtain ⟨M,h₁,h₂⟩ := hZ i (hmem hi)
      exact h₁.mono h₂
    · rw [sum_const,card_range,nsmul_eq_mul]
      push_cast
      rfl
  obtain ⟨I,ρ,ε,hG,-⟩ := hS q₁ (hpow J₁ le_rfl).2 le_rfl
  have hΛ := (hG.levels 0 (Nat.zero_le I) t).one_le
  have hm₀ : (0:ℝ) < m := by linarith [hG.factor]
  have hϑ : 0 ≤ ϑ := le_trans (by positivity) hG.remainder
  have hsum {v : ℕ → ℝ} {A x y : ℝ} (hA : 0 ≤ A) (hx : 0 ≤ x) (hx' : x < 1) (hy : 1 ≤ y*(1-x)) (hv : ∀ i ≤ J₁, v i ≤ A*x^(J₁-i)+τ) : ∑ i ∈ range (J₁+1), v i ≤ A*y+(J₁+1)*τ := by
    calc _ ≤ ∑ i ∈ range (J₁+1), (A*x^(J₁-i)+τ) := sum_le_sum fun i hi => hv i (hmem hi)
      _ = A*∑ i ∈ range (J₁+1), x^(J₁-i)+(J₁+1)*τ := by rw [sum_add_distrib,mul_sum,sum_const,card_range,nsmul_eq_mul]; push_cast; rfl
      _ ≤ _ := add_le_add_left (mul_le_mul_of_nonneg_left (reflected hx hx' hy J₁) hA) _
  refine ⟨∑ i ∈ range (J₁+1), W i,∑ i ∈ range (J₁+1), F i,∑ i ∈ range (J₁+1), Q i,?_,⟨hclouds fun i hi => (hW i hi).2.1.1,hclouds fun i hi => (hW i hi).2.1.2⟩,?_,?_,?_⟩
  · rw [map_sum,sum_congr rfl fun i hi => (hW i (hmem hi)).1,sum_sub_distrib,sum_add_distrib,sum_comm]
    congr 2
    refine sum_congr rfl fun p _ => ?_
    rw [← sum_smul,band_sum K q₀ J₁ p,sum_range_succ]
    congr 2
    · exact sum_congr rfl fun i hi => by simp only [piece,ite_eq_left (mem_range.mp hi)]
    · simp only [piece,ite_eq_right (lt_irrefl J₁)]
      rfl
  · refine (dev_sum hR.herm (β:=β) (range (J₁+1)) W).trans ((hsum (A:=6080*c₀^3*U*k*(q₁*(Λ/m))) (x:=3/4) (y:=4) (by positivity) (by norm_num) (by norm_num) (by norm_num) fun i hi => ?_).trans (le_of_eq ?_))
    · refine (hW i hi).2.2.1.trans (add_le_add ?_ le_rfl)
      have h₁ := hvol i hi
      calc _ = 6080*c₀^3*k*(q₁*(Λ/m))*√(vol i) := by ring
        _ ≤ 6080*c₀^3*k*(q₁*(Λ/m))*(U*(3/4)^(J₁-i)) := mul_le_mul_of_nonneg_left h₁ (by positivity)
        _ = _ := by ring
    · simp only [tiny,τ,Nc,c₀,q₁]
      ring
  · refine (dev_sum hR.herm (β:=β) (range (J₁+1)) F).trans ((hsum (A:=6080*c₀^3*U*k*(ê q₁+ϑ)) (x:=9/10) (y:=10) (by positivity) (by norm_num) (by norm_num) (by norm_num) fun i hi => ?_).trans (le_of_eq ?_))
    · refine (hW i hi).2.2.2.1.trans (add_le_add ?_ le_rfl)
      have h₁ := hvol i hi
      have h₂ : ê (2^i*q₀)+ϑ ≤ (6/5)^(J₁-i)*(ê q₁+ϑ) := by
        have h₃ : (1:ℝ) ≤ (6/5)^(J₁-i) := one_le_pow₀ (by norm_num)
        have h₄ := hdecay i hi
        have h₅ := le_mul_of_one_le_left hϑ h₃
        rw [mul_add]
        exact add_le_add h₄ h₅
      have h₆ : (3/4:ℝ)^(J₁-i)*(6/5)^(J₁-i) = (9/10)^(J₁-i) := by rw [← mul_pow]; norm_num
      calc _ ≤ 6080*c₀^3*(U*(3/4)^(J₁-i))*k*((6/5)^(J₁-i)*(ê q₁+ϑ)) := (mul_le_mul_of_nonneg_left h₂ (by positivity)).trans (mul_le_mul_of_nonneg_right (by gcongr) (by positivity))
        _ = 6080*c₀^3*U*k*(ê q₁+ϑ)*((3/4)^(J₁-i)*(6/5)^(J₁-i)) := by ring
        _ = _ := by rw [h₆]
    · simp only [tiny,τ,Nc,c₀,q₁]
      ring
  · refine (dev_sum hR.herm (β:=β) (range (J₁+1)) Q).trans ((sum_le_sum fun i hi => (hW i (hmem hi)).2.2.2.2).trans_eq ?_)
    rw [sum_const,card_range,nsmul_eq_mul]
    push_cast
    rfl

end Kpz.ThermalOrder
