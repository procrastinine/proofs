module

public import Squeezing.PhaseArithmetic
public import Squeezing.QuadraticLimit

@[expose] public section

/-!
# Two all-time lower bounds

Pure quartic twisting has a size-independent cost floor. In contrast,
the best possible cost for a quadratic charge energy has the N^(−2/3)
scale. Both obstructions include times of arbitrarily late revivals.
The constants are chosen for elementary, uniform estimates.
-/

noncomputable section
namespace Squeezing

open ChainOperators Conjecture ChargeWave GuardHilbert

theorem Conjecture.squeezeWitness.weaken {N : ℕ} {ψ : Space N} {q q' : ℝ}
    (h : squeezeWitness ψ q) (hq : q ≤ q') : squeezeWitness ψ q' := by
  obtain ⟨hp,u,v,w,h₁,h₂,h₃⟩ := h
  exact ⟨hp,u,v,w,h₁,h₂,h₃.trans (mul_le_mul_of_nonneg_right hq hp.le)⟩

namespace ChargeWave

variable {N : ℕ} {K : Op N}

/-- A common fit at m and 3m cannot coexist with the quadratic phase
tripling identity at arbitrarily small δ. -/
theorem quadratic_fit {a t m L δ : ℝ} (hN : 0 < N)
    (hd : δ ≤ 1/10^12) (h : Fit N (wave (fun r => a*r^2) t) δ m L) :
    1/10^18 ≤ δ^3*N := by
  obtain ⟨hm,hL,hld,hdist⟩ := h.control hN hd
  let D := chord (wave (fun r => a*r^2) t)
  have hd3 : D (3*m) = 3*D m - D m^3 := by
    unfold D
    simp only [quadratic_chord] at hdist ⊢
    rw [show 4*t*a*(3*m) = 3*(4*t*a*m) by ring,distance_triple _ hdist]
  have htr : 3*m - 10^10*δ*m ≤ L*D (3*m) := by
    linarith only [(abs_le.mp h.triple).1]
  have hcn : L*D m ≤ m + 10^10*δ*m := by
    linarith only [(abs_le.mp h.center).2]
  rw [hd3] at htr
  change m/2 ≤ L * D m at hld
  have hd2 : D m^2 ≤ 8*10^10*δ := by
    apply (mul_le_mul_iff_of_pos_left hm).mp
    linarith only [htr,hcn,mul_le_mul_of_nonneg_right hld (sq_nonneg (D m))]
  have hn : 0 < (N:ℝ) := by exact_mod_cast hN
  have hm2 := pow_le_pow_left₀ (by positivity) h.low 2
  rw [div_pow,Real.sq_sqrt hn.le] at hm2
  have hp := pow_le_pow_left₀ (by positivity) hld 2
  rw [mul_pow] at hp
  have hl := pow_le_pow_left₀ hL.le h.small 2
  have he := mul_le_mul hl hd2 (sq_nonneg _) (sq_nonneg _)
  apply (mul_le_mul_iff_of_pos_right hn).mp
  linarith only [hm2,hp,he,hn]

theorem quadratic_floor (hK : Rotational K) (hN : 10^10 ≤ N)
    (a t : ℝ) {q : ℝ}
    (h : squeezeWitness (Protection.schrodinger (ChargeTorque.system K a) t (plusX N)) q) :
    (1/10^24) / (N:ℝ)^(2/3:ℝ) < q := by
  by_contra! hq
  have hn : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hp : 0 < (N:ℝ) := by linarith
  let G := (N:ℝ)^(1/3:ℝ)
  have hG : 1 ≤ G := Real.one_le_rpow hn (by norm_num)
  have hG' : 0 < G := by linarith
  have hg2 : G^2 = (N:ℝ)^(2/3:ℝ) := by
    unfold G
    rw [← Real.rpow_mul_natCast hp.le]; norm_num
  have hg3 : G^3 = (N:ℝ) := by
    unfold G
    rw [← Real.rpow_mul_natCast hp.le]; norm_num
  let δ := 1/10^12/G
  have hd : δ ≤ 1/10^12 := by
    apply (div_le_iff₀ hG').2
    linarith
  have hd' : 0 < δ := by unfold δ; positivity
  have heq : (1/10^24)/(N:ℝ)^(2/3:ℝ) = δ^2 := by
    rw [←hg2]
    unfold δ
    rw [div_pow]
    norm_num
  rw [heq] at hq
  have hw := h.weaken hq
  have hc := (HybridQuench.commute_scalar (hK.z.pow_right 2).symm (a:ℂ)).symm
  rw [ChargeTorque.system,hK.witness _ hc,←Axial.profile_quadratic,evolution] at hw
  obtain ⟨m,L,hf⟩ := fit_of_squeezing (u:=wave (fun m => a*m^2) t) hN
    (fun _ => norm_phase _) (fun _ => by simp [wave]) hd' hd hw
  have hh := quadratic_fit (by omega) hd hf
  have ht : δ^3*N = 1/10^36 := by
    unfold δ
    rw [div_pow,hg3,div_mul_cancel₀ _ hp.ne']
    norm_num
  rw [ht] at hh
  norm_num at hh

theorem quartic_floor (hK : Rotational K) (hN : 10^10 ≤ N)
    (c t : ℝ) {q : ℝ}
    (h : squeezeWitness (Protection.schrodinger
      (K+Axial.profile N (fun r => c*r^4)) t (plusX N)) q) :
    (1:ℝ)/10^24 < q := by
  by_contra! hq
  rw [hK.witness _ (Rotational.commute_profile hK.z _),evolution] at h
  let δ : ℝ := 1/10^12
  have hh := h.weaken (show q ≤ δ^2 by unfold δ; linarith)
  obtain ⟨m,L,hf⟩ := fit_of_squeezing (δ:=δ) (u:=wave (fun r => c*r^4) t) hN
    (fun _ => norm_phase _) (fun x => by dsimp only [wave]; rw [show (-x)^4=x^4 by ring])
    (by unfold δ; positivity) le_rfl hh
  obtain ⟨hm,hL,_,hs⟩ := hf.control (by omega) le_rfl
  have hid := mul_le_mul_of_nonneg_left (quartic_identity c t m hs) hL.le
  have h₀ := (abs_le.mp hf.center).1
  have h₁ := (abs_le.mp hf.left).2
  have h₂ := (abs_le.mp hf.right).2
  have h₃ := (abs_le.mp hf.triple).2
  dsimp only [δ] at h₀ h₁ h₂ h₃
  linarith only [hid,h₀,h₁,h₂,h₃,hm]

end ChargeWave
end Squeezing
