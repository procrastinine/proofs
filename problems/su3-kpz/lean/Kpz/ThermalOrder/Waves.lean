import Kpz.ThermalOrder.Growing

/-!
# Plane waves of the current

A plane wave on many consecutive blocks is a sum over the blocks, with a constant phase in each of them, up to a gradient term. The approximate primitives for the blocks give one for the plane wave.
-/

noncomputable section
namespace Kpz.ThermalOrder
open Matrix Finset Filter Kpz.Lax Kpz.LaxFamily Kpz.Setting Kpz.ThermalState Kpz.ThermalTransport Kpz.CurrentBound
open Kpz.Yangian (One Two)
open scoped Matrix.Norms.L2Operator

/-- The change of the phase over a distance. -/
theorem phase_change (k : ℝ) (x y : ℤ) : ‖ph k x-ph k y‖ ≤ |k| * |((x-y:ℤ):ℝ)| := by
  have h := ph_sub_le k 0 (x-y)
  have h₀ : ph 0 (x-y) = 1 := by simp [ph]
  rw [h₀,sub_zero] at h
  have e : ph k x-ph k y = ph k y*(ph k (x-y)-1) := by rw [mul_sub_one,← Kpz.ThermalTransport.Test.ph_add',add_sub_cancel]
  rwa [e,norm_mul,norm_ph,one_mul]

/-- Every wave number is equivalent to one of absolute value at most `π`. -/
theorem reduce_wave (k : ℝ) : ∃ k' : ℝ, |k'| ≤ Real.pi ∧ Dk k = Dk k' ∧ ∀ x : ℤ, ph k x = ph k' x := by
  let m := round (k/(2*Real.pi))
  have hp := Real.pi_pos
  refine ⟨k-2*Real.pi*m,?_,?_,fun x => ?_⟩
  · have h := abs_sub_round (k/(2*Real.pi))
    have e : k-2*Real.pi*m = 2*Real.pi*(k/(2*Real.pi)-m) := by field_simp
    rw [e,abs_mul,abs_of_pos (by positivity)]
    calc _ ≤ 2*Real.pi*(1/2) := mul_le_mul_of_nonneg_left h (by positivity)
      _ = _ := by ring
  · unfold Dk
    rw [show (k-2*Real.pi*m)/2 = k/2-m*Real.pi by ring,Real.sin_sub_int_mul_pi,abs_mul,abs_zpow,abs_neg,abs_one,_root_.one_zpow,one_mul]
  · unfold ph
    rw [Complex.exp_eq_exp_iff_exists_int]
    first
      | exact ⟨-(m*x),by push_cast; ring⟩
      | exact ⟨m*x,by push_cast; ring⟩

variable {d : ℕ} [NeZero d] {η : Bond d} {β : ℝ} {ψ : One d} {ι : Type} [Fintype ι] {D : ι → One d} {n : ℕ} {C κ b Λ : ℝ} {ε N : ℕ → ℝ}

/-- An approximate primitive of a plane wave on `K` blocks of `s` sites. -/
theorem Solved.wave (hψ : Admissible η ψ) {S s : ℕ} (hS : Solved (η.HZ 0 (n+1)) (fieldEnergy η β ψ n) 1 (fun i => placeAt (η.jcur2 (D i)) n) Λ ε N S) (hs : s < S) (hR : Rates (fieldEnergy η β ψ n) 1 C κ) (hc : ∀ i, η.Conserves (D i)) (hb₀ : 0 < b) (hb : ∀ i, ‖η.jcur2 (D i)‖ ≤ b)
    (hj : ∀ i, Field (fieldEnergy η β ψ n) 1 3 b (fun x => placeAt (η.jcur2 (D i)) n (x-0))) (i : ι) (hs' : 8 ≤ s) {o K : ℕ} (ho : s+1 ≤ o) (ho' : o+K*s+s ≤ n) (hε : 0 ≤ ε s) (hεΛ : ε s ≤ Λ*s)
    (hN : (K+8)*(C*Real.exp (-(κ*s))*fillNorm η b n (N s) s^2) ≤ (ε s*√s)^2) (k : ℝ) :
    ∃ W : Obs d (n+1), deviation (fieldEnergy η β ψ n) 1 (dot (η.HZ 0 (n+1)) W-∑ x ∈ box n, waveWeight k o (K*s) x•placeAt (η.jcur2 (D i)) n x) ≤ (3*ε s+16*C*b*(|k| * s))*√(K*s:ℕ) ∧
      deviation (fieldEnergy η β ψ n) 1 W ≤ 3*Λ*s*√(K*s:ℕ) := by
  have hH := hψ.exponent β n
  have hC := hR.one_le
  have hs₀ : (0:ℝ) < s := by exact_mod_cast (by omega : 0 < s)
  let j := placeAt (η.jcur2 (D i)) n
  have hF := hS.filled hψ hc hb i hs hs' 0 le_rfl zero_le_one (lo:=o) (hi:=o+K*s) (by exact_mod_cast ho) (by exact_mod_cast ho')
  simp only [sub_zero] at hF
  obtain ⟨W,E,h₁,-,⟨h₂,h₃⟩,-⟩ := hF.sum hR (by omega) K (fun i => ph k (i*s:ℕ)) (fun i _ => (norm_ph _ _).le) o le_rfl le_rfl (mul_le_mul_of_nonneg_right hεΛ (Real.sqrt_nonneg _)) (by positivity) hN
  let a (y : ℤ) : ℂ := ph k (y-o)-ph k ((y-o)/s*s)
  have ha (y : ℤ) : ‖a y‖ ≤ |k| * s := by
    refine (phase_change k _ _).trans (mul_le_mul_of_nonneg_left ?_ (abs_nonneg k))
    have e : (y-o:ℤ)-(y-o)/s*s = (y-o)%s := by have := Int.emod_add_mul_ediv (y-o) s; linarith
    rw [e]
    have h₀ : (0:ℤ) < s := by omega
    have l₁ := Int.emod_nonneg (y-o) h₀.ne'
    have l₂ := (Int.emod_lt_of_pos (y-o) h₀).le
    rw [abs_of_nonneg (by exact_mod_cast l₁)]
    exact_mod_cast l₂
  have hwave : ∑ x ∈ box n, waveWeight k o (K*s) x•j x = ∑ y ∈ Ico (o:ℤ) (o+K*s), ph k (y-o)•j y := by
    have hz : ((o+K*s+s:ℕ):ℤ) ≤ n := by exact_mod_cast ho'
    push_cast at hz
    have hsub : Ico (o:ℤ) (o+K*s) ⊆ box n := fun y hy => by
      have := mem_Ico.mp hy
      exact mem_Icc.mpr ⟨by omega,by omega⟩
    rw [← sum_subset hsub fun y _ hy => by
      rw [waveWeight,ite_eq_right (by rw [mem_Ico] at hy; push_cast; exact hy),zero_smul]]
    exact sum_congr rfl fun y hy => by rw [waveWeight,ite_eq_left (by have := mem_Ico.mp hy; push_cast; exact this)]
  have hsplit : ∑ y ∈ Ico (o:ℤ) (o+K*s), ph k (y-o)•j y = ∑ i ∈ range K, ph k (i*s:ℕ)•∑ y ∈ Ico ((o:ℤ)+i*s) (o+i*s+s), j y+∑ y ∈ Ico (o:ℤ) (o+K*s), a y•j y := by
    have e₁ : ∑ i ∈ range K, ph k (i*s:ℕ)•∑ y ∈ Ico ((o:ℤ)+i*s) (o+i*s+s), j y = ∑ y ∈ Ico (o:ℤ) (o+K*s), ph k ((y-o)/s*s)•j y := by
      rw [sum_blocks]
      refine sum_congr rfl fun i _ => ?_
      rw [smul_sum]
      refine sum_congr rfl fun y hy => ?_
      have := mem_Ico.mp hy
      have e₂ : (y-(o:ℤ))/s = i := by
        rw [Int.ediv_eq_iff_of_pos (by omega)]
        constructor <;> nlinarith
      rw [e₂]
      push_cast
      rfl
    rw [e₁,← sum_add_distrib]
    refine sum_congr rfl fun y _ => ?_
    rw [← add_smul]
    congr 1
    simp only [a]
    ring
  have hsmall := hR.locals (l:=3) (A:=fun y => placeAt (η.jcur2 (D i)) n (y-0)) (hj i).1 hb₀ (fun y => (placeAt_norm _ _ _).trans (hb i)) (Ico (o:ℤ) (o+K*s)) a
  simp only [sub_zero] at hsmall
  have hroot : √(∑ y ∈ Ico (o:ℤ) (o+K*s), ‖a y‖^2) ≤ |k| * s*√(K*s:ℕ) := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
    refine (sum_le_sum fun y _ => pow_le_pow_left₀ (norm_nonneg _) (ha y) 2).trans_eq ?_
    have e₁ : ((o:ℤ)+K*s-o).toNat = K*s := by omega
    have e₂ : (|k| * s*√(K*s:ℕ))^2 = (|k| * s)^2*(K*s:ℕ) := by rw [mul_pow _ (√_),Real.sq_sqrt (Nat.cast_nonneg _)]
    rw [sum_const,Int.card_Ico,nsmul_eq_mul,e₁,e₂,mul_comm]
  have hKs (A : ℝ) : 3*√(K:ℝ)*(A*√(s:ℝ)) = 3*A*√(K*s:ℕ) := by rw [Nat.cast_mul,Real.sqrt_mul (Nat.cast_nonneg _)]; ring
  refine ⟨W,?_,h₂.trans_eq ((hKs _).trans (by ring))⟩
  have e : dot (η.HZ 0 (n+1)) W-∑ x ∈ box n, waveWeight k o (K*s) x•j x = E-∑ y ∈ Ico (o:ℤ) (o+K*s), a y•j y := by
    rw [hwave,hsplit,h₁]
    abel
  change deviation _ _ (dot (η.HZ 0 (n+1)) W-∑ x ∈ box n, waveWeight k o (K*s) x•j x) ≤ _
  rw [e]
  refine (dev_sub hH _ _).trans ?_
  calc _ ≤ 3*ε s*√(K*s:ℕ)+4*C*((3:ℕ)+1)*b*(|k| * s*√(K*s:ℕ)) := add_le_add (h₃.trans_eq (hKs _)) (hsmall.trans (mul_le_mul_of_nonneg_left hroot (by positivity)))
    _ = _ := by push_cast; ring

end Kpz.ThermalOrder
