module

public import Squeezing.GraphEnergyMeanSplit

@[expose] public section

/-!
# A pressure estimate uniform down to a small spectral gap

Write P as a sum of short and long bonds. The cost of a tilt uses the
short row bound and the long Frobenius norm. Its spectral constraint
is imposed on the original full matrix.
-/

noncomputable section
namespace Squeezing.GraphEnergy.MeanField
open ChainOperators GuardHilbert HybridCasimir HybridGibbs Conjecture Thermal
  Mixed MixedNoise Velocity.Pointer SpinTraces OAT
open scoped InnerProductSpace

variable {N : ℕ} {P S : Mat N} {a b c d e u v M L q δ : ℝ}

theorem Short.scale (h : Short S M) (ha : 0 ≤ a) (hu : a ≤ u) :
    Short (a • S) (u*M) := by
  refine ⟨⟨h.row_bound.symm.smul _,fun i => ?_⟩,fun i j => ?_,fun i => ?_⟩
  · simp only [Matrix.smul_apply,smul_eq_mul,abs_mul,abs_of_nonneg ha,←Finset.mul_sum]
    exact mul_le_mul hu (h.row_bound.row _) (Finset.sum_nonneg fun _ _ => abs_nonneg _) (ha.trans hu)
  · exact mul_nonneg ha (h.positive _ _)
  simp [Matrix.smul_apply,h.hollow]

theorem split_probe_size (P : Mat N) (hn : 0 < N) (ha : 0 ≤ a) (hu : a ≤ u)
    (hb : |b| ≤ u) :
    frob (perturbed P a b) ≤ 2*u^2*(frob P+1) := by
  have hx : a^2 ≤ u^2 := pow_le_pow_left₀ ha hu 2
  have hy : b^2 ≤ u^2 := sq_le_sq.mpr (hb.trans (le_abs_self _))
  linarith only [perturbed_size P hn a b,hy,
    mul_le_mul_of_nonneg_right hx (frob_nonneg P)]

def splitError (N : ℕ) (u M δ F : ℝ) :=
  N*(1536*(u*M)^2) + error N (3*(4*u)/2) δ (6*u^2*(F+1))

theorem split_probe (hp : Regular P 0) (hg : Gap P c) (hn : 0 < N)
    (hs : Short S M) (hM : 0 ≤ M) (hv : 0 ≤ v) (hu : v ≤ u)
    (hb : |b| ≤ u) (he : |e| ≤ u)
    (h₁ : -u*c ≤ b) (h₂ : -v*c ≤ e)
    (hx : u+b ≤ L) (hz : v+e ≤ L) (h : Support u L q)
    (hδ : 0 < δ) (hδ' : δ ≤ 1) :
    Capped (coupling P u v + coupling (uniform N) b e)
      (N*q + splitError N u M δ (frob (P-S))) := by
  have h₀ := hv.trans hu
  have hsum (a t : ℝ) :
      a • S + perturbed (P-S) a t = perturbed P a t := by
    rw [perturbed,perturbed,smul_sub]
    abel
  have kx : Local (u • S + perturbed (P-S) u b) (4*u) := by
    rw [hsum]
    apply perturbed_local hp le_rfl hn
    rw [abs_of_nonneg h₀]
    linarith only [hb,h₀]
  have kz : Local (v • S + perturbed (P-S) v e) (4*u) := by
    rw [hsum]
    apply perturbed_local hp le_rfl hn
    rw [abs_of_nonneg hv]
    linarith only [he,hu,h₀]
  have tx : Top (u • S + perturbed (P-S) u b) L := by
    rw [hsum]
    exact perturbed_top hg hn h₀ h₁ hx
  have tz : Top (v • S + perturbed (P-S) v e) L := by
    rw [hsum]
    exact perturbed_top hg hn hv h₂ hz
  have hsx := hs.scale h₀ le_rfl
  have hh := split_bound h (by positivity) (by positivity) hsx hsx (hs.scale hv hu)
    kx kx kz tx tx tz hδ hδ'
  rw [hsum,hsum,split_coupling] at hh
  intro σ f
  apply (hh σ f).trans
  have ht : sizeSq (perturbed (P-S) u b) (perturbed (P-S) u b) (perturbed (P-S) v e) ≤
      6*u^2*(frob (P-S)+1) := by
    unfold sizeSq
    linarith only [split_probe_size (P-S) hn h₀ le_rfl hb,split_probe_size (P-S) hn hv hu he]
  unfold splitError error
  linarith only [div_le_div_of_nonneg_right ht (by positivity : 0 ≤ 16*δ^2)]

theorem Short.frob_le (h : Short S M) : frob S ≤ N*M^2 := by
  have hh (i : Fin N) : ∑ j, (S i j)^2 ≤ M^2 :=
    (Finset.sum_sq_le_sq_sum_of_nonneg (fun j _ => h.positive i j)).trans
      (pow_le_pow_left₀ (Finset.sum_nonneg fun j _ => h.positive i j) (h.row _ i) 2)
  simpa only [frob,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using
    Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hh i)

theorem split_frob (P S : Mat N) :
    frob P ≤ 2*frob (P-S)+2*frob S := by
  simp only [frob,Finset.mul_sum,←Finset.sum_add_distrib,Matrix.sub_apply]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  linarith only [sq_nonneg (P i j-2*S i j)]

structure GapData (P S : Mat N) (c M : ℝ) : Prop where
  regular : Regular P 0
  gap : Gap P c
  positive : 0 < c
  upper : c ≤ 1
  short : Short S M
  nonneg : 0 ≤ M

def longRatio (P S : Mat N) (c : ℝ) := (frob (P-S)+1)/(N*c^3)

theorem GapData.ratio_ge (h : GapData P S c M) :
    1/(N*c) ≤ longRatio P S c := by
  have hc := h.positive
  have hh : c^3 ≤ c := pow_le_of_le_one hc.le h.upper (by decide : 3 ≠ 0)
  by_cases hn : N = 0
  · simp [hn,longRatio]
  exact (one_div_le_one_div_of_le (by positivity : 0 < N*c^3)
    (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg _))).trans
    (div_le_div_of_nonneg_right (le_add_of_nonneg_left (frob_nonneg _)) (by positivity))

theorem GapData.frob_ratio (h : GapData P S c M) (hn : 0 < N) :
    frob P/N ≤ 2*longRatio P S c + 2*(M^2/c) := by
  have hc := h.positive
  have hN : (0:ℝ) < N := by exact_mod_cast hn
  have hh : c^3 ≤ 1 := pow_le_one₀ hc.le h.upper
  have ht : frob (P-S)/N ≤ longRatio P S c :=
    (div_le_div_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hN.le).trans
      (div_le_div_of_nonneg_left (by linarith only [frob_nonneg (P-S)]) (by positivity)
        (mul_le_of_le_one_right hN.le hh))
  have hx : M^2 ≤ M^2/c := (le_div_iff₀ hc).mpr (mul_le_of_le_one_right (sq_nonneg _) h.upper)
  apply le_trans _ (add_le_add (mul_le_mul_of_nonneg_left ht (by norm_num : (0:ℝ) ≤ 2))
    (mul_le_mul_of_nonneg_left hx (by norm_num : (0:ℝ) ≤ 2)))
  field_simp
  linarith only [split_frob P S,h.short.frob_le]

end Squeezing.GraphEnergy.MeanField
