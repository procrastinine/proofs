import Kpz.ThermalOrder.TimeVector
import Kpz.ThermalOrder.CurrentSize

/-!
# The current response at two times

With the average over time as the approximate primitive, the end response bounds the current response at a long time in terms of the responses of all charges at the shorter time that is set by the cutoff of the
ordered pairs.
-/

noncomputable section
namespace Kpz.ThermalOrder
open Matrix Finset Filter MeasureTheory Kpz.Lax Kpz.LaxFamily Kpz.Setting Kpz.Singlet Kpz.ThermalState Kpz.ThermalTransport Kpz.CurrentBound Kpz.ThermalCurrent
open Kpz.Yangian (One Two)
open Kpz.ThermalState.Block (sumSpin)
open scoped Matrix.Norms.L2Operator Topology

/-- The size of the derivative in terms of the lengths. -/
theorem time_move {B A k w N K τ s σ μ y : ℝ} (hB : 0 < B) (hA : 0 ≤ A) (hk : 1 ≤ k) (hw : 1 ≤ w) (hN : 0 < N) (hK : 0 ≤ K) (hKN : K*w ≤ 2*N) (hτ : τ = w/k) (hσ : 0 ≤ σ) (hs : s ≤ k*σ) (hμ₀ : 0 ≤ μ)
    (hμ : μ^2 = A*(N*τ*(s+1)+τ^2*(11*w))) (hy₀ : 0 ≤ y) (hy : y ≤ B*(√w+(μ+√(K*w))/(√w*τ))) : y^2 ≤ 3*B^2*((1+11*A)*w+(A+2)*k^2*(N*(σ+1)/w^2)) := by
  have hw₀ : 0 < w := by linarith
  have hk₀ : 0 < k := by linarith
  have hτ₀ : 0 < τ := by rw [hτ]; positivity
  let v := √w
  have hv : 0 < v := Real.sqrt_pos.mpr hw₀
  have hv₂ : v^2 = w := Real.sq_sqrt hw₀.le
  have h₁ : y^2 ≤ B^2*(3*(w+μ^2/(w*τ^2)+K*w/(w*τ^2))) := by
    refine (pow_le_pow_left₀ hy₀ hy 2).trans ?_
    rw [mul_pow]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg B)
    let a := v
    let b := μ/(v*τ)
    let c := √(K*w)/(v*τ)
    have e : v+(μ+√(K*w))/(v*τ) = a+b+c := by simp only [a,b,c]; ring
    have e₁ : b^2 = μ^2/(w*τ^2) := by simp only [b]; rw [div_pow,mul_pow,hv₂]
    have e₂ : c^2 = K*w/(w*τ^2) := by simp only [c]; rw [div_pow,mul_pow,hv₂,Real.sq_sqrt (by positivity)]
    change (v+(μ+√(K*w))/(v*τ))^2 ≤ _
    rw [e,← e₁,← e₂,← hv₂]
    nlinarith [sq_nonneg (a-b),sq_nonneg (b-c),sq_nonneg (a-c)]
  have hkσ : s+1 ≤ k*(σ+1) := by nlinarith
  have h₂ : μ^2/(w*τ^2) ≤ A*(k^2*(N*(σ+1)/w^2)+11*w) := by
    have e₁ : μ^2/(w*τ^2) = A*(k*(N*(s+1)/w^2)+11) := by
      rw [hμ,hτ]
      field_simp
    rw [e₁]
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ (by linarith)) hA
    calc _ ≤ k*(N*(k*(σ+1))/w^2) := by gcongr
      _ = _ := by ring
  have h₃ : K*w/(w*τ^2) ≤ 2*(k^2*(N*(σ+1)/w^2)) := by
    calc _ ≤ 2*N/(w*τ^2) := by gcongr
      _ = 2*(k^2*(N*1/w^2))/w := by rw [hτ]; field_simp
      _ ≤ 2*(k^2*(N*1/w^2)) := div_le_self (by positivity) hw
      _ ≤ _ := by gcongr; linarith
  refine h₁.trans ?_
  have : B^2*(3*(w+μ^2/(w*τ^2)+K*w/(w*τ^2))) ≤ B^2*(3*(w+A*(k^2*(N*(σ+1)/w^2)+11*w)+2*(k^2*(N*(σ+1)/w^2)))) := by gcongr
  refine this.trans_eq ?_
  ring

/-- The arithmetic of the response at two times. -/
theorem time_arithmetic {T ℓ χ B A k w N D₀ V σ u v : ℝ} (hT : 1 ≤ T) (hℓ : 0 < ℓ) (hχ : 0 < χ) (hw : 1 ≤ w) (hA : 0 ≤ A) (hN : 0 < N) (hV : 0 ≤ V) (hσ : 0 ≤ σ) (hTN : T^2 ≤ N)
    (hu : u ≤ 2*B^2*N*w) (hv : v ≤ 3*B^2*((1+11*A)*w+(A+2)*k^2*(N*(σ+1)/w^2))) (h : T^3*(ℓ/(2*χ))^2 ≤ 12*(u/(N*χ)+T^2*(v/(N*χ)))*(V+2*T*D₀^2)) :
    T^3 ≤ (4*χ^2/ℓ^2)*(12*(B^2/χ)*(2+3*(1+11*A)+3*(A+2)*k^2)*(1+2*D₀^2))*((w+T^2*(σ+1)/w^2)*(V+T)) := by
  have hw₀ : 0 < w := by linarith
  have hT₀ : 0 < T := by linarith
  let y := w+T^2*(σ+1)/w^2
  have hy : 0 ≤ y := by positivity
  have hy₁ : w ≤ y := le_add_of_nonneg_right (by positivity)
  have hy₂ : T^2*(σ+1)/w^2 ≤ y := le_add_of_nonneg_left hw₀.le
  have h₁ : u/(N*χ) ≤ B^2/χ*(2*y) := by
    calc _ ≤ 2*B^2*N*w/(N*χ) := by gcongr
      _ = B^2/χ*(2*w) := by field_simp
      _ ≤ _ := by gcongr
  have h₂ : T^2*(v/(N*χ)) ≤ B^2/χ*(3*(1+11*A)*y+3*(A+2)*k^2*y) := by
    calc _ ≤ T^2*(3*B^2*((1+11*A)*w+(A+2)*k^2*(N*(σ+1)/w^2))/(N*χ)) := by gcongr
      _ = B^2/χ*(3*(1+11*A)*(T^2/N*w)+3*(A+2)*k^2*(T^2*(σ+1)/w^2)) := by field_simp
      _ ≤ B^2/χ*(3*(1+11*A)*(1*y)+3*(A+2)*k^2*y) := by
        have : T^2/N ≤ 1 := (div_le_one hN).mpr hTN
        gcongr
      _ = _ := by ring
  have h₃ : V+2*T*D₀^2 ≤ (1+2*D₀^2)*(V+T) := by nlinarith [mul_nonneg (sq_nonneg D₀) hV]
  have h₄ : T^3*(ℓ/(2*χ))^2 ≤ 12*(B^2/χ)*(2+3*(1+11*A)+3*(A+2)*k^2)*(1+2*D₀^2)*(y*(V+T)) := by
    calc _ ≤ 12*(B^2/χ*(2*y)+B^2/χ*(3*(1+11*A)*y+3*(A+2)*k^2*y))*((1+2*D₀^2)*(V+T)) := h.trans (by gcongr)
      _ = _ := by ring
  have e : T^3 = (4*χ^2/ℓ^2)*(T^3*(ℓ/(2*χ))^2) := by
    field_simp
    norm_num
  rw [e]
  calc _ ≤ (4*χ^2/ℓ^2)*(12*(B^2/χ)*(2+3*(1+11*A)+3*(A+2)*k^2)*(1+2*D₀^2)*(y*(V+T))) := mul_le_mul_of_nonneg_left h₄ (by positivity)
    _ = _ := by ring

/-- The lengths of the chain and of the blocks. -/
theorem time_lengths {S T : ℝ} (hS : 1 ≤ S) (hT : 1 ≤ T) {w : ℕ} (m : ℕ) (hw : 1 ≤ w) (hwT : 13*(w:ℝ) ≤ T) (hTw : T ≤ (w:ℝ)^2) (hm : (m:ℝ) ≤ T) (hS' : 20*(4*S)^4 ≤ w) :
    ∃ r K : ℕ, T ≤ r ∧ Fits S T m (3*w) w r K ∧ 6 ≤ K ∧ K*w ≤ r^4+5*w ∧ K*w ≤ 2*r^4 ∧ edges (r^4+4*r+4) ≤ w^9 ∧ T^2 ≤ (r^4:ℕ) := by
  let r := ⌈2*S*T⌉₊
  have hT₀ : 0 < T := by linarith
  have hw₀ : (1:ℝ) ≤ w := by exact_mod_cast hw
  have hST : T ≤ S*T := le_mul_of_one_le_left hT₀.le hS
  have e₁ : 2*S*T ≤ r := Nat.le_ceil _
  have e₂ : (r:ℝ) ≤ 4*(S*T) := by
    have := Nat.ceil_lt_add_one (show 0 ≤ 2*S*T by positivity)
    change (r:ℝ) < _ at this
    linarith
  have e₃ : 2*T ≤ r := by linarith
  have e₄ : 13*w+m ≤ 2*r := by
    have : 13*(w:ℝ)+m ≤ 2*r := by linarith
    exact_mod_cast this
  have hr₁ : 1 ≤ r := by omega
  have hr₄ : r ≤ r^4 := Nat.le_self_pow (by norm_num) r
  have hr₅ : 4*r ≤ r^4 := by
    have h₀ : 13 ≤ 2*r := by omega
    calc 4*r ≤ (r*r)*r := Nat.mul_le_mul_right r (by nlinarith)
      _ ≤ (r*r)*r*r := Nat.le_mul_of_pos_right _ hr₁
      _ = _ := by ring
  have hdiv := Nat.div_add_mod (r^4) w
  have hmod := Nat.mod_lt (r^4) hw
  have hK : (r^4/w+5)*w = w*(r^4/w)+5*w := by ring
  have hq : 1 ≤ r^4/w := (Nat.one_le_div_iff hw).mpr (by omega)
  refine ⟨r,r^4/w+5,by linarith,⟨e₁,e₃,by omega,by omega,by omega,by omega,by omega⟩,by omega,by omega,by omega,?_,?_⟩
  · have h₁ : edges (r^4+4*r+4) ≤ 20*r^4 := by
      change 2*(r^4+4*r+4+1) ≤ _
      omega
    have h₂ : (20:ℝ)*r^4 ≤ (w:ℝ)^9 := by
      calc _ ≤ 20*(4*(S*T))^4 := by gcongr
        _ = 20*(4*S)^4*T^4 := by ring
        _ ≤ w*((w:ℝ)^2)^4 := by gcongr
        _ = _ := by ring
    exact h₁.trans (by exact_mod_cast h₂)
  · have h₁ : T ≤ r := by linarith
    calc T^2 ≤ (r:ℝ)^2 := pow_le_pow_left₀ hT₀.le h₁ 2
      _ ≤ (r:ℝ)^4 := pow_le_pow_right₀ (by exact_mod_cast hr₁) (by norm_num)
      _ = _ := by push_cast; rfl

variable {d v m₁ : ℕ} [NeZero d] {η : Bond d} {β : ℝ} {ψ : One d} {ι : Type} [Fintype ι] {D : ι → One d} {c : ι × ι → ℝ} {Z L R : Obs d v} {q : One d}

/-- **The response at two times.** The variance of the current up to the time `2T` is bounded from below in terms of the responses of all charges at any shorter time `w` that is at least the square root of `T`. -/
theorem EndConserved.time_growth (he : EndConserved η D c Z L R m₁) (hC : Charges η β ψ D) (G : GibbsLimit η β ψ) (hc : η.Conserves q) (hqψ : Commute q ψ) (hp : 0 < G.susceptibility q) (hq : qᴴ = q) (hs : ∀ i, 0 < G.susceptibility (D i))
    (hz : ∀ n, ∀ x : ℤ, gibbs (fieldEnergy η β ψ n) 1 (spinAt q n x) = 0) {ℓ : ℝ} (hℓ : 0 < ℓ) (hend : ∀ᶠ n in atTop, ℓ ≤ ‖gibbs (fieldEnergy η β ψ n) 1 (placeAt L n 0*sumSpin q (n+1))‖) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ T : ℝ in atTop, ∀ w : ℕ, T ≤ (w:ℝ)^2 → C*w ≤ T →
      T^3 ≤ C*(((w:ℝ)+T^2*(∑ i, (G.charge (D i) (hC.conserved i) (hs i)).spectrum.symm.diffusivity w+1)/(w:ℝ)^2)*((∫ s in (0:ℝ)..2*T, (G.charge q hc hp).spectrum.symm.variance 0 s)+T)) := by
  obtain ⟨S,D₀,ε₀,hS,hD₀,hε₀,hbound⟩ := he.response_bound hC G hc hqψ hp hq hz hℓ hend
  obtain ⟨B,k,hB,hk,htest⟩ := (he.local_form hC.conserved).test_time hC
  obtain ⟨h₀,r₀,hbound⟩ := hbound 9
  have hsize (i : ι) := current_size G (hC.conserved i) (hs i) (hC.herm i)
  choose S' A hS' hA hsize using hsize
  let χ := G.susceptibility q
  have hχ : 0 < χ := hp
  let A₀ := ∑ i, A i
  have hA₀ (i : ι) : A i ≤ A₀ := single_le_sum (f:=A) (fun i _ => (hA i).le) (mem_univ i)
  have hA₁ : 0 ≤ A₀ := sum_nonneg fun i _ => (hA i).le
  let S₀ := ∑ i, S' i
  have hS₀ (i : ι) : S' i ≤ S₀ := single_le_sum (f:=S') (fun i _ => zero_le_one.trans (hS' i)) (mem_univ i)
  have hS₁ : 0 ≤ S₀ := sum_nonneg fun i _ => zero_le_one.trans (hS' i)
  let C₁ := (4*χ^2/ℓ^2)*(12*(B^2/χ)*(2+3*(1+11*A₀)+3*(A₀+2)*k^2)*(1+2*D₀^2))
  have hC₁ : 0 ≤ C₁ := by positivity
  let X (i : ι) := (G.charge (D i) (hC.conserved i) (hs i)).spectrum.symm
  let X₀ := (G.charge q hc hp).spectrum.symm
  refine ⟨C₁+S₀+13,by linarith,?_⟩
  have hB' : ∀ᶠ w : ℕ in atTop, B*(w:ℝ)⁻¹ ≤ ε₀ := by
    have := (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).const_mul B
    rw [mul_zero] at this
    exact this.eventually_le_const hε₀
  obtain ⟨w₁,hw₁⟩ := eventually_atTop.mp ((htest 9).and (hB'.and (eventually_ge_atTop (h₀+⌈k⌉₊+⌈20*(4*S)^4⌉₊+1))))
  obtain ⟨r₁,hr₁⟩ := eventually_atTop.mp ((eventually_all.mpr hsize).and (eventually_ge_atTop r₀))
  filter_upwards [eventually_ge_atTop ((w₁:ℝ)^2+r₁+(m₁+v+3:ℕ)+1)] with T hT w hTw hwT
  have hT₁ : 1 ≤ T := by linarith [show (0:ℝ) ≤ (w₁:ℝ)^2+r₁+(m₁+v+3:ℕ) by positivity]
  have hww : w₁ ≤ w := by
    have h₁ : (w₁:ℝ)^2 ≤ (w:ℝ)^2 := by linarith [show (0:ℝ) ≤ r₁+(m₁+v+3:ℕ) by positivity]
    exact_mod_cast le_of_sq_le_sq h₁ (Nat.cast_nonneg w)
  obtain ⟨ht₁,ht₂,ht₃⟩ := hw₁ w hww
  have hw₀ : (1:ℝ) ≤ w := by exact_mod_cast (by omega : 1 ≤ w)
  have hwT' : (C₁+S₀+13)*(w:ℝ) = C₁*w+S₀*w+13*w := by ring
  have hkw : k ≤ w := (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈k⌉₊ ≤ w))
  have hSw : 20*(4*S)^4 ≤ w := (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈20*(4*S)^4⌉₊ ≤ w))
  have hC₁w : 0 ≤ C₁*(w:ℝ) := by positivity
  have hS₁w : 0 ≤ S₀*(w:ℝ) := by positivity
  obtain ⟨r,K,hTr,hfit,hK₆,hK₅,hK₂,hn,hTN⟩ := time_lengths hS hT₁ (m₁+v+3) (by omega) (by linarith) hTw (by linarith [show (0:ℝ) ≤ (w₁:ℝ)^2+r₁ by positivity]) hSw
  have hrr : r₁ ≤ r := by
    have : (r₁:ℝ) ≤ r := by linarith [show (0:ℝ) ≤ (w₁:ℝ)^2+(m₁+v+3:ℕ) by positivity]
    exact_mod_cast this
  obtain ⟨hsize,hr₀⟩ := hr₁ r hrr
  obtain ⟨-,c₄,-,c₅,c₆,c₇,-⟩ := id hfit
  let N := r^4
  let n₁ := N+4*r+4
  let n := edges n₁
  let H₀ := η.HZ 0 (n+1)
  let H := fieldEnergy η β ψ n
  have hnn : n = 2*(n₁+1) := rfl
  have hN₀ : (0:ℝ) < N := lt_of_lt_of_le (by positivity) hTN
  let τ := (w:ℝ)/k
  have hk₀ : 0 < k := by linarith
  have hτ₁ : 1 ≤ τ := (one_le_div hk₀).mpr hkw
  have hτ₀ : 0 < τ := by linarith
  have hkτ : k*τ = w := mul_div_cancel₀ _ hk₀.ne'
  have hτw : τ ≤ w := div_le_self (by linarith) hk
  let a : ℤ := (n₁+1:ℕ)-2*w
  let s := ∑ i, (X i).diffusivity τ
  let σ := ∑ i, (X i).diffusivity w
  have hσ₀ : 0 ≤ σ := sum_nonneg fun i _ => (X i).diffusivity_nonneg (by linarith)
  have hs₀ (i : ι) : (X i).diffusivity τ ≤ s := single_le_sum (f:=fun i => (X i).diffusivity τ) (fun i _ => (X i).diffusivity_nonneg hτ₀) (mem_univ i)
  have hs₁ : 0 ≤ s := sum_nonneg fun i _ => (X i).diffusivity_nonneg hτ₀
  have hsσ : s ≤ k*σ := by
    simp only [s,σ]
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    have := (X i).diffusivity_mono hτ₀ hτw
    rw [← hkτ,mul_assoc,mul_left_comm,hkτ] at this
    exact le_of_mul_le_mul_left this hτ₀
  let μ₂ := A₀*(N*τ*(s+1)+τ^2*(11*w))
  have hμ₂ : 0 ≤ μ₂ := by positivity
  let μ := √μ₂
  have hKw : ((K*w:ℕ):ℤ) = (K:ℤ)*w := by push_cast; rfl
  have hKw' : (((K+6)*w:ℕ):ℤ) = (K:ℤ)*w+6*w := by push_cast; ring
  have hKw₁ : (r^4:ℤ)+4*w ≤ (K:ℤ)*w := by exact_mod_cast c₇
  have hKw₂ : (K:ℤ)*w ≤ (r^4:ℤ)+5*w := by exact_mod_cast hK₅
  have hsizes (i : ι) (M : ℕ) (hM : K*w ≤ M) (hM' : M ≤ (K+6)*w) (t : ℝ) (h₀ : 0 ≤ t) (h₁ : t ≤ τ) : deviation H 1 (drift H₀ (∑ x ∈ Ico a (a+(M:ℕ)), placeAt (η.jcur2 (D i)) n x) t) ≤ μ := by
    have hM₁ : (K:ℤ)*w ≤ M := by exact_mod_cast hM
    have hM₂ : (M:ℤ) ≤ (K:ℤ)*w+6*w := by rw [← hKw']; exact_mod_cast hM'
    refine Real.le_sqrt_of_sq_le ((hsize i τ (11*w) (Ico a (a+(M:ℕ))) hτ₁ ?_ (by positivity) ?_ ?_ t h₀ h₁).trans ?_)
    · have : S' i*τ ≤ S₀*w := mul_le_mul (hS₀ i) hτw hτ₀.le hS₁
      linarith
    · intro x hx
      have := mem_Ico.mp hx
      refine mem_Ico.mpr ⟨?_,?_⟩
      · simp only [a,n₁,N]; push_cast at this ⊢; omega
      · simp only [a,n₁,N]; push_cast at this ⊢; linarith
    · rw [Int.card_Ico,show (a+(M:ℕ)-a).toNat = M by omega]
      have : (M:ℤ) ≤ (r^4:ℕ)+11*w := by push_cast; linarith
      exact_mod_cast this
    · have h₂ : (0:ℝ) ≤ N*τ := by positivity
      have := hs₀ i
      have h₃ : 0 ≤ (X i).diffusivity τ := (X i).diffusivity_nonneg hτ₀
      simp only [μ₂]
      exact mul_le_mul (hA₀ i) (by gcongr) (by positivity) hA₁
  obtain ⟨Y,y₁,y₂,y₃⟩ := ht₁ n K a τ μ hn hK₆ (by simp only [a,n₁,N]; push_cast; have := c₆; zify at this; linarith) (by
    have h₁ : 5*(w:ℤ)+2*(3*w)+2*w+(m₁+v+3) ≤ 4*r := by exact_mod_cast c₅
    have h₂ : (0:ℤ) ≤ v := Int.natCast_nonneg v
    have h₃ : (n:ℤ) = 2*(r^4+4*r+4+1) := by rw [hnn]; simp only [n₁,N]; push_cast; ring
    have h₄ : ((K:ℤ)+6)*w = K*w+6*w := by ring
    rw [h₃,h₄]
    simp only [a,n₁,N]
    push_cast
    linarith) hτ₁ hkτ.le (Real.sqrt_nonneg _) fun i t h₀ h₁ => ⟨hsizes i _ le_rfl (Nat.mul_le_mul_right _ (by omega)) t h₀ h₁,hsizes i _ (Nat.mul_le_mul_right _ (by omega)) le_rfl t h₀ h₁⟩
  have hKN : (K:ℝ)*w ≤ 2*N := by exact_mod_cast hK₂
  have hu : deviation H 1 Y^2 ≤ 2*B^2*N*w := by
    calc _ ≤ (B*√((K:ℝ)*w*w))^2 := pow_le_pow_left₀ (dev_nonneg _ _ _) y₂ 2
      _ = B^2*(K*w*w) := by rw [mul_pow,Real.sq_sqrt (by positivity)]
      _ ≤ B^2*(2*N*w) := by gcongr
      _ = _ := by ring
  have hv := time_move hB hA₁ hk hw₀ hN₀ (Nat.cast_nonneg K) hKN (rfl : τ = w/k) hσ₀ hsσ (Real.sqrt_nonneg μ₂) (Real.sq_sqrt hμ₂) (dev_nonneg H 1 (dot H₀ Y)) y₁
  have hb := hbound T _ _ (3*w) w r K _ (softCutoff_taper (by omega)) (by omega) hr₀ (by linarith) hfit hn Y le_rfl le_rfl fun x X' hX => (y₃ x X' (hX.mono (by push_cast; linarith [show (0:ℝ) ≤ v from Nat.cast_nonneg v]))).trans
    (mul_le_mul_of_nonneg_right ht₂ (norm_nonneg _))
  have hV : 0 ≤ ∫ s in (0:ℝ)..2*T, X₀.variance 0 s := intervalIntegral.integral_nonneg (by linarith) fun s _ => X₀.variance_nonneg 0 s
  refine (time_arithmetic (k:=k) hT₁ hℓ hχ hw₀ hA₁ hN₀ hV hσ₀ hTN hu hv hb).trans ?_
  exact mul_le_mul_of_nonneg_right (show C₁ ≤ C₁+S₀+13 by linarith) (by positivity)

end Kpz.ThermalOrder
