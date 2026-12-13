module

public import Quench.Waves.Eigenvalue
public import Quench.Waves.Connectivity
public import Quench.Bethe.Least
public import Quench.Rapidities.Four

/-!
# Selecting the untwisted arrow ground state from the free endpoint
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Bethe.Pairings

open Matrix Real Set Four FK.Network.Fourier
open scoped Classical

variable {n : ℕ} [NeZero n] {γ e b : ℝ} {s : Bit}

theorem untwisted (n : ℕ) [NeZero n] (hg : 0 ≤ γ) (he : γ ≤ π/2) :
    Perron.PositiveAt (realB n (cos γ) 0) (candidate n (γ,0)) := by
  let X := Set.Icc (0:ℝ) (π/2)
  let : Nonempty (Half n) := ⟨start n⟩
  let : PreconnectedSpace X := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  have hc (p : X) : 0 ≤ cos p.val :=
    cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [p.property.1,pi_pos]) p.property.2
  refine Perron.positive_branch (M := fun p : X => realB n (cos p.val) 0)
    (e := fun p => candidate n (p.val,0)) ?_
    (continuousOn_iff_continuous_domRestrict.mp (candidate_centre n).1)
    (fun p => realB_nonneg _ _ (hc p)) (fun p => realB_linked _ _ (hc p)) ?_
    (p₀ := ⟨π/2,by exact ⟨by positivity,le_rfl⟩⟩) ?_ ⟨γ,hg,he⟩
  · intro y z
    unfold realB arrowMatrix
    apply continuous_finsetSum
    intro i _
    split_ifs <;> fun_prop
  · intro p
    obtain ⟨v,hv,h⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr
      (candidate_det n p.property.1 p.property.2 (c := 0) (by norm_num))
    rw [B_zero,sub_mulVec,smul_mulVec,one_mulVec,sub_eq_zero] at h
    exact real_part hv h
  · change Perron.PositiveAt (realB n (cos (π/2)) 0) _
    rw [cos_pi_div_two]
    exact free_positive n

theorem untwisted_zero (n : ℕ) [NeZero n] :
    Perron.PositiveAt (realB n 1 0) (candidate n (0,0)) := by
  simpa only [cos_zero] using untwisted n (γ := 0) le_rfl (by positivity)

theorem chain_of_B {v : Half n → ℝ} (he : realB n 1 s *ᵥ v = b • v) :
    arrowChain n s *ᵥ v = (2*(n:ℝ) - 2*b) • v := by
  rw [arrowChain_eq,sub_mulVec,smul_mulVec,one_mulVec,smul_mulVec,he,smul_smul,sub_smul]

theorem B_of_chain {v : Half n → ℝ} (he : arrowChain n s *ᵥ v = e • v) :
    realB n 1 s *ᵥ v = ((2*(n:ℝ)-e)/2) • v := by
  rw [arrowChain_eq,sub_mulVec,smul_mulVec,one_mulVec,smul_mulVec] at he
  funext i
  have h := congrFun he i
  simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul] at h ⊢
  linarith

theorem in_levels {v : Half n → ℝ} (hv : v ≠ 0) (he : realB n 1 s *ᵥ v = b • v) :
    2*(n:ℝ) - 2*b ∈ realLevels (arrowChain n s) :=
  ⟨fun i => (v i:ℂ), fun h => hv (funext fun i => congrArg Complex.re (congrFun h i)),
    complexify (chain_of_B he)⟩

theorem periodic_level (n : ℕ) [NeZero n] :
    IsLeast (realLevels (arrowChain n 0)) (2*(n:ℝ)-2*candidate n (0,0)) := by
  have hp := untwisted_zero n
  constructor
  · obtain ⟨v,hv,h⟩ := hp
    exact in_levels (fun h₀ => (hv (start n)).ne' (congrFun h₀ _)) h
  rintro e ⟨z,hz,he⟩
  obtain ⟨v,hv,h⟩ := real_part hz he
  have hb := (le_abs_self _).trans (hp.bound (realB_nonneg _ _ zero_le_one)
    (fun _ _ => le_rfl) hv (B_of_chain h))
  linarith

theorem periodic_energy (n : ℕ) [NeZero n] :
    (Potts.ringVacuum Colour n).energy = 2*(n:ℝ)-2*candidate n (0,0) := by
  obtain ⟨a,_,ha,_,ha',_⟩ := arrow_levels n
  exact ((ring_least Colour n).unique ha).trans (ha'.unique (periodic_level n))
end Quench.Bethe.Pairings
end
