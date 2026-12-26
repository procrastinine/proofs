import Kpz.ThermalOrder.Sizes
import Kpz.ThermalOrder.Blocks

/-!
# Approximate primitives on all shorter blocks

Suppose that the total currents on all blocks shorter than `h` are time derivatives up to an error that decreases as a small power of the length. This provides the grids of approximate primitives that are used at the
length `h`.
-/

noncomputable section
namespace Kpz.ThermalOrder
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Setting Kpz.ThermalState Kpz.ThermalTransport
open Kpz.Yangian (One Two)
open scoped Matrix.Norms.L2Operator

/-- A bound for the error that decreases as a power of the length of the block. -/
def loss (K₀ B δ : ℝ) (s : ℕ) : ℝ := K₀*(B/s)^δ

section loss
variable {K₀ B δ : ℝ} {s t : ℕ}

theorem loss_nonneg (hK : 0 ≤ K₀) (hB : 0 ≤ B) (s : ℕ) : 0 ≤ loss K₀ B δ s := mul_nonneg hK (Real.rpow_nonneg (by positivity) _)

theorem loss_ratio (hB : 0 ≤ B) (hs : 0 < s) (ht : 0 < t) : loss K₀ B δ s = ((t:ℝ)/s)^δ*loss K₀ B δ t := by
  have hs' : (0:ℝ) < s := by exact_mod_cast hs
  have ht' : (0:ℝ) < t := by exact_mod_cast ht
  unfold loss
  rw [mul_left_comm,← Real.mul_rpow (by positivity) (by positivity)]
  congr 2
  field_simp

theorem loss_anti (hK : 0 ≤ K₀) (hB : 0 ≤ B) (hδ : 0 ≤ δ) (hs : 0 < s) (hst : s ≤ t) : loss K₀ B δ t ≤ loss K₀ B δ s := by
  have hs' : (0:ℝ) < s := by exact_mod_cast hs
  have hst' : (s:ℝ) ≤ t := by exact_mod_cast hst
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) (div_le_div_of_nonneg_left hB hs' hst') hδ) hK

/-- The error of a total current increases with the length. -/
theorem loss_root (hK : 0 ≤ K₀) (hB : 0 ≤ B) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1/2) (hst : s ≤ t) : loss K₀ B δ s*√s ≤ loss K₀ B δ t*√t := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · rw [Nat.cast_zero,Real.sqrt_zero,mul_zero]
    exact mul_nonneg (loss_nonneg hK hB t) (Real.sqrt_nonneg _)
  have hs' : (0:ℝ) < s := by exact_mod_cast hs
  have ht' : (0:ℝ) < t := by exact_mod_cast hs.trans_le hst
  have hst' : 1 ≤ (t:ℝ)/s := (one_le_div hs').mpr (by exact_mod_cast hst)
  rw [loss_ratio hB hs (hs.trans_le hst)]
  have h₁ : ((t:ℝ)/s)^δ ≤ √(t/s) := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hst' hδ'
  have h₂ : √((t:ℝ)/s)*√s = √t := by rw [← Real.sqrt_mul (by positivity),div_mul_cancel₀ _ hs'.ne']
  have h₃ := loss_nonneg (δ:=δ) hK hB t
  calc _ ≤ √(t/s)*loss K₀ B δ t*√s := by gcongr
    _ = loss K₀ B δ t*(√(t/s)*√s) := by ring
    _ = _ := by rw [h₂]
end loss

variable {d n : ℕ} [NeZero d] {ι : Type}

/-- The sites outside a neighbourhood of a block. -/
def Out (x : ℤ) (s : ℕ) (k : Fin (n+1)) : Prop := (k.val:ℝ) < x-s/2 ∨ (x:ℝ)+3/2*s < k.val

/-- Approximate primitives for all blocks shorter than `h`. -/
def Solved (H₀ H : Obs d (n+1)) (β : ℝ) (j : ι → ℤ → Obs d (n+1)) (Λ : ℝ) (ε N : ℕ → ℝ) (h : ℕ) : Prop :=
  ∀ s < h, ∀ i, ∀ x : ℤ, s ≤ x → x+2*s ≤ n → Prim H₀ H β (Out x s) (Λ*s*√s) (ε s*√s) (N s) (lump (j i) x s)

variable {η : Bond d} {β Λ K₀ B δ b : ℝ} {D : ι → One d} {N : ℕ → ℝ} {h : ℕ}

theorem Out.mono {x y : ℤ} {s t : ℕ} (h₁ : 2*x-t ≤ 2*y-s) (h₂ : 2*y+3*s ≤ 2*x+3*t) (k : Fin (n+1)) (hk : Out x t k) : Out y s k := by
  have h₁' : 2*(x:ℝ)-t ≤ 2*y-s := by exact_mod_cast h₁
  have h₂' : 2*(y:ℝ)+3*s ≤ 2*x+3*t := by exact_mod_cast h₂
  rcases hk with hk | hk
  · exact .inl (by linarith)
  · exact .inr (by linarith)

/-- The currents on short blocks near a longer block. -/
theorem Solved.short {H₀ H : Obs d (n+1)} {j : ι → ℤ → Obs d (n+1)} (hS : Solved H₀ H β j Λ (loss K₀ B δ) N h) (hK : 0 ≤ K₀) (hB : 0 ≤ B) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1/2) (hΛ : 0 ≤ Λ) (hN : Monotone N) (i : ι) {x : ℤ} {k : ℕ} {lo hi : ℤ}
    (hk : 4*k ≤ h) (hk₀ : 0 < h) (hlo : 4*x-h ≤ 4*lo) (hhi : 4*hi ≤ 4*x+5*h) (hx : h ≤ x) (hx' : x+2*h ≤ n) : Short H₀ H β (Out x h) (Λ*k*√k) (loss K₀ B δ k*√k) (N k) (j i) k lo hi := by
  intro y s hs h₁ h₂
  have hs' : (s:ℝ) ≤ k := by exact_mod_cast hs
  obtain ⟨W,k₁,k₂,k₃,k₄⟩ := hS s (by omega) i y (by omega) (by omega)
  refine ⟨W,k₁.trans ?_,k₂.trans (loss_root hK hB hδ hδ' hs),k₃.trans (hN hs),k₄.mono fun q hq => Out.mono (by omega) (by omega) q hq⟩
  gcongr

/-- The norm of a primitive and of its error. -/
def fillNorm (η : Bond d) (b : ℝ) (n : ℕ) (N : ℝ) (s : ℕ) : ℝ := 2*(1+n*‖η.h‖)*N+s*b

variable [Fintype ι]

/-- Blocks of one length, for the currents and for the currents shifted by one site. -/
theorem Solved.filled {ε : ℕ → ℝ} (hψ : Admissible η ψ) (hc : ∀ i, η.Conserves (D i)) (hb : ∀ i, ‖η.jcur2 (D i)‖ ≤ b) (hS : Solved (η.HZ 0 (n+1)) (fieldEnergy η β ψ n) 1 (fun i => placeAt (η.jcur2 (D i)) n) Λ ε N h) (i : ι) {s : ℕ} (hs : s < h) (hs' : 8 ≤ s) (t : ℤ) (ht : 0 ≤ t) (ht' : t ≤ 1) {lo hi : ℤ}
    (hlo : s+1 ≤ lo) (hhi : hi+s ≤ n) : Filled (η.HZ 0 (n+1)) (fieldEnergy η β ψ n) 1 (fun x => placeAt (η.jcur2 (D i)) n (x-t)) (Λ*s*√s) (ε s*√s) (fillNorm η b n (N s) s) s lo hi := by
  intro x h₁ h₂
  have hH := hψ.exponent β n
  obtain ⟨W,k₁,k₂,k₃,k₄⟩ := hS s hs i (x-t) (by omega) (by omega)
  have hN := (norm_nonneg _).trans k₃
  have hb₀ := (norm_nonneg _).trans (hb i)
  have hs₀ : (8:ℝ) ≤ s := by exact_mod_cast hs'
  have ht₀ : (0:ℝ) ≤ t := by exact_mod_cast ht
  have ht₁ : (t:ℝ) ≤ 1 := by exact_mod_cast ht'
  have e : ∑ y ∈ Ico x (x+s), placeAt (η.jcur2 (D i)) n (y-t) = lump (placeAt (η.jcur2 (D i)) n) (x-t) s := by
    unfold lump
    refine sum_nbij' (fun y => y-t) (fun y => y+t) (fun y hy => ?_) (fun y hy => ?_) (fun y _ => by ring) (fun y _ => by ring) fun _ _ => rfl
    · have := mem_Ico.mp hy; exact mem_Ico.mpr ⟨by omega,by omega⟩
    · have := mem_Ico.mp hy; exact mem_Ico.mpr ⟨by omega,by omega⟩
  have hJ : ‖lump (placeAt (η.jcur2 (D i)) n) (x-t) s‖ ≤ s*b := by
    refine (norm_sum_le_of_le _ fun y _ => (placeAt_norm _ _ _).trans (hb i)).trans_eq ?_
    rw [sum_const,Int.card_Ico,nsmul_eq_mul]
    simp
  have c₁ : ((x-t:ℤ):ℝ) = x-t := by push_cast; rfl
  have right : Avoid (fun k => (x:ℝ)-t+3/2*s < (k.val:ℝ)) W := k₄.mono fun k hk => .inr (by rw [c₁]; exact hk)
  have left : Avoid (fun k => (k.val:ℝ) < (x:ℝ)-t-s/2) W := k₄.mono fun k hk => .inl (by rw [c₁]; exact hk)
  refine ⟨centered _ 1 W,dot (η.HZ 0 (n+1)) W-lump (placeAt (η.jcur2 (D i)) n) (x-t) s,⟨?_,⟨centered_mean hH _,?_⟩,⟨(dev_centered hH _).trans_le k₁,k₂⟩,⟨(Avoid.mono right fun k hk => ?_).centered _ _,?_⟩,⟨(Avoid.mono left fun k hk => ?_).centered _ _,?_⟩,⟨?_,?_⟩⟩⟩
  · rw [dot_centered,e]
    abel
  · rw [gibbs_sub,Kpz.ThermalOrder.dot_mean (hψ.stationary β n).commute,lump,gibbs_sum,sum_eq_zero fun y _ => current_mean hψ (hc i) n y,sub_zero]
  · linarith
  · refine ((dot_right right).mono fun k hk => by linarith).sub (Avoid.sum _ _ fun y hy => Avoid.mono (placeAt_near _ n y) fun k hk => ?_)
    have : (y:ℝ) < x-t+s := by exact_mod_cast (mem_Ico.mp hy).2
    refine lt_of_lt_of_le ?_ (le_abs_self _)
    push_cast
    linarith
  · linarith
  · refine ((dot_left left).mono fun k hk => by linarith).sub (Avoid.sum _ _ fun y hy => Avoid.mono (placeAt_near _ n y) fun k hk => ?_)
    have : (x:ℝ)-t ≤ y := by exact_mod_cast (mem_Ico.mp hy).1
    rw [abs_sub_comm]
    refine lt_of_lt_of_le ?_ (le_abs_self _)
    push_cast
    linarith
  · have : 0 ≤ n*‖η.h‖*N s := by positivity
    refine (centered_norm hH _).trans ?_
    unfold fillNorm
    have : 0 ≤ s*b := by positivity
    linarith
  · refine (norm_sub_le _ _).trans ((add_le_add (dot_norm η W) hJ).trans ?_)
    have : 2*(n*‖η.h‖)*‖W‖ ≤ 2*(n*‖η.h‖)*N s := by gcongr
    unfold fillNorm
    linarith

omit [NeZero d] [Fintype ι] in
theorem currents_form (j : ι → ℤ → Obs d (n+1)) (p : ι × ι) (e : ι) (i : Fin 5) (s : Fin 3) : ∃ (a : ι) (t : ℤ), 0 ≤ t ∧ t ≤ 1 ∧ currents j p e i s = fun x => j a (x-t) := by
  have h₀ (a : ι) : j a = fun x => j a (x-0) := by simp only [sub_zero]
  fin_cases i <;> fin_cases s
  · exact ⟨p.1,0,le_rfl,zero_le_one,h₀ _⟩
  · exact ⟨p.2,0,le_rfl,zero_le_one,h₀ _⟩
  · exact ⟨e,0,le_rfl,zero_le_one,h₀ _⟩
  · exact ⟨p.1,0,le_rfl,zero_le_one,h₀ _⟩
  · exact ⟨p.2,0,le_rfl,zero_le_one,h₀ _⟩
  · exact ⟨e,0,le_rfl,zero_le_one,h₀ _⟩
  · exact ⟨p.1,1,zero_le_one,le_rfl,rfl⟩
  · exact ⟨p.2,0,le_rfl,zero_le_one,h₀ _⟩
  · exact ⟨e,0,le_rfl,zero_le_one,h₀ _⟩
  · exact ⟨p.1,0,le_rfl,zero_le_one,h₀ _⟩
  · exact ⟨p.2,0,le_rfl,zero_le_one,h₀ _⟩
  · exact ⟨e,0,le_rfl,zero_le_one,h₀ _⟩
  · exact ⟨p.1,1,zero_le_one,le_rfl,rfl⟩
  · exact ⟨p.2,0,le_rfl,zero_le_one,h₀ _⟩
  · exact ⟨e,0,le_rfl,zero_le_one,h₀ _⟩

variable {C κ N' : ℝ} {m P a₀ q₀ Q l : ℕ} {lo hi : ℤ}

/-- The errors on the grid of width `ρ`. -/
def gridLoss (K₀ B δ : ℝ) (m ρ q : ℕ) : ℝ := loss K₀ B δ ρ*((m:ℝ)^δ)^(max q 1)

theorem gridLoss_eq (hB : 0 ≤ B) (hm : 0 < m) {k q : ℕ} (hq : 1 ≤ q) (hqk : q ≤ k) : gridLoss K₀ B δ m (m^k) q = loss K₀ B δ (m^(k-q)) := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have h : (m:ℝ)^k/(m:ℝ)^(k-q) = (m:ℝ)^q := by
    rw [div_eq_iff (by positivity),← pow_add]
    congr 1
    omega
  rw [gridLoss,max_eq_left hq,loss_ratio (s:=m^(k-q)) (t:=m^k) hB (pow_pos hm _) (pow_pos hm _),mul_comm]
  congr 1
  push_cast
  rw [h,← Real.rpow_natCast,← Real.rpow_natCast,← Real.rpow_mul hm'.le,← Real.rpow_mul hm'.le,mul_comm]

/-- Numbers for the grids in a block of `h` sites. The grids have widths that are powers of `m`, at least `m^a₀`, and are refined `P` times. -/
structure Mesh (η : Bond d) (C κ b Λ K₀ B δ : ℝ) (l : ℕ) (N : ℕ → ℝ) (n h m P a₀ q₀ Q : ℕ) (N' : ℝ) : Prop where
  factor : 6*Λ ≤ m
  one_le : 1 ≤ Λ
  slow : ((100*m:ℕ):ℝ)^δ ≤ 2
  many : 1 ≤ P
  finer : P ≤ a₀
  finest : 8 ≤ m^(a₀-P)
  wide : 2*l ≤ m^a₀
  start : 100*m^a₀ ≤ q₀
  top : Q ≤ h
  norm : fillNorm η b n (N Q) Q ≤ N'
  small : (2*m^P+8)*(C*Real.exp (-(κ*(m^(a₀-P):ℕ)))*N'^2) ≤ loss K₀ B δ h^2
  coarse : loss K₀ B δ 1 ≤ (m^(a₀-P):ℕ)

theorem fillNorm_mono (hb : 0 ≤ b) (hN : Monotone N) (hN₀ : ∀ s, 0 ≤ N s) {s t : ℕ} (hst : s ≤ t) : fillNorm η b n (N s) s ≤ fillNorm η b n (N t) t := by
  have h₁ : (s:ℝ) ≤ t := by exact_mod_cast hst
  have h₂ := hN hst
  unfold fillNorm
  gcongr

/-- The grids for all distances. -/
theorem Solved.supply (hψ : Admissible η ψ) (hM : Mesh η C κ b Λ K₀ B δ l N n h m P a₀ q₀ Q N') (hC : 0 ≤ C) (hκ : 0 < κ) (hK : 0 ≤ K₀) (hB : 0 ≤ B) (hδ : 0 ≤ δ) (hN : Monotone N) (hN₀ : ∀ s, 0 ≤ N s) (hc : ∀ i, η.Conserves (D i)) (hb : ∀ i, ‖η.jcur2 (D i)‖ ≤ b) (hb₀ : 0 ≤ b)
    (hS : Solved (η.HZ 0 (n+1)) (fieldEnergy η β ψ n) 1 (fun i => placeAt (η.jcur2 (D i)) n) Λ (loss K₀ B δ) N h) (hlo : Q+1 ≤ lo) (hhi : hi+Q ≤ n) (p : ι × ι) (e : ι) (i : Fin 5) :
    Supply (η.HZ 0 (n+1)) (fieldEnergy η β ψ n) 1 C κ (currents (fun i => placeAt (η.jcur2 (D i)) n) p e i) Λ (fun q => 4*loss K₀ B δ q) N' m P Q (m^a₀) (m^a₀) q₀ Q lo hi l ((2*(Λ/m))^P) := by
  intro q hq hq'
  have hΛ := hM.one_le
  have hm₆ : (6:ℝ) ≤ m := by linarith [hM.factor]
  have hm₁ : 6 ≤ m := by exact_mod_cast hm₆
  have hm : 0 < m := by omega
  have hmδ : 1 ≤ (m:ℝ)^δ := Real.one_le_rpow (by linarith) hδ
  have hmδ' : (m:ℝ)^δ ≤ 2 := le_trans (Real.rpow_le_rpow (by positivity) (by push_cast; linarith) hδ) hM.slow
  have hstart := hM.start
  have hpow : 0 < m^a₀ := pow_pos hm _
  let a := Nat.log m (q/100)
  have hq₁ : q/100 ≠ 0 := by omega
  have ha₁ : m^a ≤ q/100 := Nat.pow_log_le_self m hq₁
  have ha₂ : q/100 < m^(a+1) := Nat.lt_pow_succ_log_self (by omega) _
  have ha₃ : a₀ ≤ a := Nat.le_log_of_pow_le (by omega) (by omega)
  have ha₄ : a < m^a := Nat.lt_pow_self (by omega)
  have hq₀ : 0 < q := by omega
  have pos (k : ℕ) : 0 < m^k := pow_pos hm k
  have level (k : ℕ) (hk : a₀ ≤ k) (hk' : k ≤ a) (s : Fin 3) : Levels (η.HZ 0 (n+1)) (fieldEnergy η β ψ n) 1 C κ (currents (fun i => placeAt (η.jcur2 (D i)) n) p e i s) Λ (gridLoss K₀ B δ m (m^k)) N' m P (m^k) lo hi := by
    have hkP : P ≤ k := hM.finer.trans hk
    have hka : m^k ≤ m^a := Nat.pow_le_pow_right hm hk'
    have hdiv (q : ℕ) (h : q ≤ k) : m^k/m^q = m^(k-q) := Nat.pow_div h hm
    have hfine (q : ℕ) (h : q ≤ P) : m^(a₀-P) ≤ m^(k-q) := Nat.pow_le_pow_right hm (by omega)
    have hcoarse (q : ℕ) : m^(k-q) ≤ m^k := Nat.pow_le_pow_right hm (by omega)
    have hbig (q : ℕ) (h : q ≤ P) : (m^(a₀-P):ℕ) ≤ ((m^(k-q):ℕ):ℝ) := by exact_mod_cast hfine q h
    refine ⟨by omega,hM.many,pow_dvd_pow m hkP,pos k,fun q h₁ h₂ => ?_,fun q h₁ h₂ => ?_,fun q => ?_,fun q h₁ h₂ => ?_,hΛ,?_,?_⟩
    · have h₃ := hfine q h₂
      have h₄ := hcoarse q
      have h₅ := hM.finest
      have h₆ := hM.top
      obtain ⟨a₁,t,t₁,t₂,ht⟩ := currents_form (fun i => placeAt (η.jcur2 (D i)) n) p e i s
      rw [ht,hdiv q (by omega),gridLoss_eq hB hm h₁ (by omega)]
      intro x hx hx'
      obtain ⟨W,E,hWE⟩ := hS.filled hψ hc hb a₁ (s:=m^(k-q)) (by omega) (by omega) t t₁ t₂ (lo:=lo) (hi:=hi) (by omega) (by omega) x hx hx'
      have hle : fillNorm η b n (N (m^(k-q))) (m^(k-q)) ≤ N' := (fillNorm_mono hb₀ hN hN₀ (by omega)).trans hM.norm
      exact ⟨W,E,⟨hWE.flow,hWE.mean,hWE.size,hWE.right,hWE.left,⟨hWE.norm.1.trans hle,hWE.norm.2.trans hle⟩⟩⟩
    · rw [hdiv q (by omega),gridLoss_eq hB hm h₁ (by omega)]
      have h₃ := hbig q h₂
      have h₄ : loss K₀ B δ h ≤ loss K₀ B δ (m^(k-q)) := loss_anti hK hB hδ (pos _) (by have := hcoarse q; have := hM.top; omega)
      have h₅ := loss_nonneg (δ:=δ) hK hB h
      have h₆ : (m:ℝ)^q ≤ (m:ℝ)^P := pow_le_pow_right₀ (by linarith) h₂
      calc _ ≤ (2*(m:ℝ)^P+8)*(C*Real.exp (-(κ*(m^(a₀-P):ℕ)))*N'^2) := by gcongr
        _ ≤ loss K₀ B δ h^2 := hM.small
        _ ≤ _ := by
          refine pow_le_pow_left₀ h₅ (h₄.trans (le_mul_of_one_le_right (h₅.trans h₄) (Real.one_le_sqrt.mpr ?_))) 2
          exact_mod_cast pos (k-q)
    · exact mul_nonneg (loss_nonneg hK hB _) (by positivity)
    · rw [hdiv q (by omega),gridLoss_eq hB hm h₁ (by omega)]
      have h₃ := hbig q h₂
      calc _ ≤ loss K₀ B δ 1 := loss_anti hK hB hδ one_pos (pos _)
        _ ≤ _ := hM.coarse
        _ ≤ _ := h₃
        _ ≤ _ := le_mul_of_one_le_left (Nat.cast_nonneg _) hΛ
    · simp [gridLoss]
    · refine le_trans ?_ hM.norm
      have := hN₀ Q
      unfold fillNorm
      positivity
  refine ⟨a-a₀,fun i => m^(a-i),fun i => gridLoss K₀ B δ m (m^(a-i)),⟨fun i hi s => level (a-i) (by omega) (by omega) s,hM.factor,fun i q r hqr => ?_,fun i q => ?_,fun i hi => ?_,?_,fun i hi => ?_,le_rfl⟩,?_,?_,?_,?_⟩
  · refine mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hmδ (max_le_max hqr le_rfl)) (loss_nonneg hK hB _)
  · have h₁ := loss_nonneg (δ:=δ) hK hB (m^(a-i))
    unfold gridLoss
    rcases Nat.eq_zero_or_pos q with rfl | hq
    · have : 0 ≤ loss K₀ B δ (m^(a-i))*((m:ℝ)^δ)^1 := by positivity
      rw [show max (0+1) 1 = 1 from rfl,show max 0 1 = 1 from rfl]
      linarith
    · rw [max_eq_left (by omega),max_eq_left (by omega),pow_succ]
      have : 0 ≤ loss K₀ B δ (m^(a-i))*((m:ℝ)^δ)^q := by positivity
      nlinarith
  · rw [← pow_add]
    congr 1
    omega
  · rw [show a-(a-a₀) = a₀ by omega]
    exact hM.wide
  · change gridLoss K₀ B δ m (m^(a-i)) 1 ≤ _
    have h₁ : loss K₀ B δ (m^(a-i)) = ((m:ℝ)^δ)^i*loss K₀ B δ (m^a) := by
      rcases Nat.eq_zero_or_pos i with rfl | hi'
      · simp
      · rw [← gridLoss_eq hB hm hi' (by omega),gridLoss,max_eq_left hi',mul_comm]
    have h₂ : loss K₀ B δ (m^a) ≤ 2*loss K₀ B δ q := by
      rw [loss_ratio (t:=q) hB (pos a) hq₀]
      refine mul_le_mul_of_nonneg_right (le_trans (Real.rpow_le_rpow (by positivity) ?_ hδ) hM.slow) (loss_nonneg hK hB q)
      rw [div_le_iff₀ (by exact_mod_cast pos a)]
      have : q ≤ 100*m*m^a := by
        rw [pow_succ] at ha₂
        have : 100*m*m^a = 100*(m^a*m) := by ring
        omega
      exact_mod_cast this
    have h₃ := loss_nonneg (δ:=δ) hK hB q
    have h₄ := loss_nonneg (δ:=δ) hK hB (m^a)
    rw [gridLoss,max_self,pow_one,h₁]
    calc _ ≤ 2^i*(2*loss K₀ B δ q)*2 := by gcongr
      _ = _ := by ring
  · change 100*m^(a-0) ≤ q
    rw [Nat.sub_zero]
    omega
  · change m^a₀ ≤ m^(a-(a-a₀))
    rw [show a-(a-a₀) = a₀ by omega]
  · change m^(a-(a-a₀)) ≤ m^a₀
    rw [show a-(a-a₀) = a₀ by omega]
  · omega

end Kpz.ThermalOrder
