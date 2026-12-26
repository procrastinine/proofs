import Kpz.ThermalState.FieldCoercive
import Kpz.ThermalState.HalfLine
import Kpz.ThermalState.RealWindow
import Kpz.ThermalOrder.Position
import Kpz.ThermalOrder.Drift

/-!
# The time integral of a current with slowly varying weights

For the filtration we take the operators on the first sites of an open chain, with the thermal inner product. The energy moves this filtration by one step, and a current is nearly orthogonal to the operators on sites
to its left. The time integral of a current with slowly varying weights is therefore controlled by the time integral of the total current.
-/

noncomputable section
namespace Kpz.ThermalOrder
open Matrix Finset Kpz.Setting Kpz.Singlet Kpz.LaxFamily Kpz.Lax Kpz.ThermalState Kpz.ThermalTransport Kpz.Yangian
open scoped Matrix.Norms.L2Operator InnerProductSpace

section Space
variable {ι : Type*} [Fintype ι] [DecidableEq ι] (H : Matrix ι ι ℂ) (β : ℝ)

/-- The time derivative on the space of Hilbert–Schmidt operators. -/
def motion : EuclideanSpace ℂ (ι × ι) →ₗ[ℂ] EuclideanSpace ℂ (ι × ι) :=
  (hsEquiv.toLinearMap ∘ₗ (Complex.I•(LinearMap.mulLeft ℂ H-LinearMap.mulRight ℂ H))) ∘ₗ hsEquiv.symm.toLinearMap

theorem motion_apply (X : Matrix ι ι ℂ) : motion H (hsEquiv X) = hsEquiv (spinDeriv H X) := by
  simp only [motion,LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply]
  rfl

theorem motion_rep {H₀ : Matrix ι ι ℂ} (hc : Commute H H₀) (X : Matrix ι ι ℂ) : motion H₀ (Weighted.rep H β X) = Weighted.rep H β (spinDeriv H₀ X) := by
  change motion H₀ (hsEquiv (X*weight H (β/2))) = hsEquiv (spinDeriv H₀ X*weight H (β/2))
  have hc : H₀*weight H (β/2) = weight H (β/2)*H₀ := (commute_weight H (β/2) hc).eq.symm
  rw [motion_apply]
  refine congrArg _ ?_
  rw [spinDeriv,spinDeriv,Matrix.smul_mul,Matrix.sub_mul,Matrix.mul_assoc X,← hc]
  simp only [Matrix.mul_assoc]

theorem motion_skew (hH : Hᴴ = H) (u v : EuclideanSpace ℂ (ι × ι)) : ⟪motion H u,v⟫_ℂ = -⟪u,motion H v⟫_ℂ := by
  obtain ⟨X,rfl⟩ := hsEquiv.surjective u
  obtain ⟨V,rfl⟩ := hsEquiv.surjective v
  rw [motion_apply,motion_apply,inner_hsEquiv,inner_hsEquiv,spinDeriv,spinDeriv,conjTranspose_smul,conjTranspose_sub,conjTranspose_mul,conjTranspose_mul,hH,Matrix.smul_mul,Matrix.mul_smul,trace_smul,trace_smul,
    Matrix.sub_mul,Matrix.mul_sub,trace_sub,trace_sub,Complex.star_def,Complex.conj_I]
  have h₁ : trace (H*Xᴴ*V) = trace (Xᴴ*(V*H)) := by
    rw [Matrix.mul_assoc,trace_mul_comm,Matrix.mul_assoc]
  rw [h₁,Matrix.mul_assoc Xᴴ H V]
  simp only [smul_eq_mul]
  ring

theorem rep_surjective : Function.Surjective (Weighted.rep H β) := fun u => by
  refine ⟨hsEquiv.symm u*weight H (-(β/2)),?_⟩
  change hsEquiv (hsEquiv.symm u*weight H (-(β/2))*weight H (β/2)) = u
  rw [Matrix.mul_assoc,weight_neg_mul,Matrix.mul_one,LinearEquiv.apply_symm_apply]

end Space

variable {d n : ℕ} [NeZero d] (η : Bond d) (β : ℝ) (ψ : One d)

/-- The operators on the first `k` sites as vectors in the thermal Hilbert space. -/
def early (n k : ℕ) : Submodule ℂ (EuclideanSpace ℂ (Cfg d (n+1) × Cfg d (n+1))) where
  carrier := {u | ∃ X : Obs d (n+1), Before k X ∧ Weighted.rep (fieldEnergy η β ψ n) 1 X = u}
  add_mem' := by
    rintro _ _ ⟨X,hX,rfl⟩ ⟨V,hV,rfl⟩
    exact ⟨X+V,hX.add hV,map_add _ _ _⟩
  zero_mem' := ⟨0,Avoid.zero,map_zero _⟩
  smul_mem' := by
    rintro z _ ⟨X,hX,rfl⟩
    exact ⟨z•X,hX.smul z,map_smul _ _ _⟩

variable {η β ψ} in
theorem early_mem {k : ℕ} {X : Obs d (n+1)} (h : Before k X) : Weighted.rep (fieldEnergy η β ψ n) 1 X ∈ early η β ψ n k := ⟨X,h,rfl⟩

/-- The derivative of an operator on the first `k` sites, apart from the bond at the end. -/
theorem dot_split {k : ℕ} {X : Obs d (n+1)} (h : Before k X) : ∃ V : Obs d (n+1), Before k V ∧ dot (η.HZ 0 (n+1)) X = V+dot (if 0 < k then placeAt η.h n (k-1:ℕ) else 0) X := by
  classical
  refine ⟨∑ j ∈ (Ico 0 n).filter (· + 1 < k),dot (placeAt η.h n (j:ℕ)) X,Avoid.sum _ _ fun j hj => ?_,?_⟩
  · have hj' := (mem_filter.mp hj).2
    have h₁ : Before k (placeAt η.h n (j:ℕ)) := (place_before η.h n j).weaken (by omega)
    exact (((h₁.mul h).sub (h.mul h₁)).smul _)
  · have hz (j : ℕ) (hj : k ≤ j) : dot (placeAt η.h n (j:ℕ)) X = 0 := dot_commute (commute_separate (h.weaken hj) (place_after η.h n j)).symm
    rw [bonds_place,dot_bonds,← sum_filter_add_sum_filter_not (Ico 0 n) (· + 1 < k)]
    congr 1
    split
    · rename_i hk
      by_cases hn : k-1 < n
      · refine sum_eq_single_of_mem (k-1) (mem_filter.mpr ⟨mem_Ico.mpr ⟨Nat.zero_le _,hn⟩,by omega⟩) fun j hj hne => hz j ?_
        have := (mem_filter.mp hj).2
        omega
      · rw [placeAt_outside _ (by omega),sum_eq_zero fun j hj => ?_]
        · simp [dot]
        · have h₁ := mem_filter.mp hj
          have h₂ := (mem_Ico.mp h₁.1).2
          omega
    · rw [sum_eq_zero fun j _ => hz j (by omega)]
      simp [dot]

/-- Imaginary time evolution of a bond is bounded uniformly in the length of the chain. -/
theorem place_imaginary (t : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (X : Obs d 2) (x : ℕ), ‖imaginary (η.HZ 0 (n+1)) t (placeAt X n x)‖ ≤ C*‖X‖ := by
  let K := |t| *(4*‖η.h‖)
  refine ⟨2*Real.exp (2*(|t| *(2*‖η.h‖))+2*K*Real.exp K),by positivity,fun n X x => ?_⟩
  by_cases hx : x+2 ≤ n+1
  · let i : Fin (n+1) := ⟨x,by omega⟩
    have hs : SupportedAt i 1 (placeAt X n x) := by
      intro j hj
      simp only [offset,i] at hj
      by_cases h : j.val < x
      · exact place_after X n x j h
      · exact place_before X n x j (by omega)
    have L := hs.layers (η:=η) (le_refl (4*‖η.h‖))
    have L' : Layers (fun j => t•nearH η i (1+j)) (placeAt X n x) K := by
      refine ⟨fun j => ?_,fun j => ?_,fun j => ?_⟩
      · rw [← smul_sub,norm_smul,Real.norm_eq_abs]
        have := mul_le_mul_of_nonneg_left (L.step j) (abs_nonneg t)
        calc _ = |t| *(2*‖nearH η i (1+j)-nearH η i (1+(j+1))‖) := by ring
          _ ≤ _ := this
      · rw [← smul_sub]
        exact (L.outer j).smul_left t
      · rw [← smul_sub]
        exact ((L.inner j).smul_left t).smul_right t
    have h₁ := L'.bounded (n-1)
    have h₂ : ‖nearH η i 1‖ ≤ 2*‖η.h‖ := by
      have := norm_nearH_step η i 0
      rwa [nearH_zero,sub_zero] at this
    rw [show 1+(n-1) = n by omega,nearH_full,imaginary_scale,norm_smul,Real.norm_eq_abs] at h₁
    refine h₁.trans ?_
    have h₃ : Real.exp (2*(|t| *‖nearH η i (1+0)‖)+2*K*Real.exp K) ≤ Real.exp (2*(|t| *(2*‖η.h‖))+2*K*Real.exp K) := by
      apply Real.exp_le_exp.mpr
      have := mul_le_mul_of_nonneg_left h₂ (abs_nonneg t)
      linarith
    calc _ ≤ 2*(‖X‖*Real.exp (2*(|t| *(2*‖η.h‖))+2*K*Real.exp K)) := by
          have := placeAt_norm X n x
          gcongr
      _ = _ := by ring
  · rw [placeAt_outside X (by omega)]
    simp only [imaginary,Matrix.mul_zero,Matrix.zero_mul,norm_zero]
    positivity

variable {ψ} in
/-- A conserved field does not change the imaginary time evolution of a bond. -/
theorem bond_imaginary (hψ : Admissible η ψ) (n x : ℕ) (t : ℝ) : imaginary (fieldEnergy η β ψ n) t (placeAt η.h n x) = imaginary (η.HZ 0 (n+1)) (β*t) (placeAt η.h n x) := by
  by_cases hx : x < n
  · have e : placeAt η.h n x = η.bondF 0 (n+1) x := by
      have := Kpz.Rows.Gate.bondF_eq_padL η 0 (L:=n+1) (o:=x) (by omega)
      rw [zero_add] at this
      rw [this,placeAt,ite_eq_left (by omega),Int.toNat_natCast]
    have h₁ : Commute (-∑ i : Fin (n+1), loc i ψ) (placeAt η.h n x) := by
      rw [e]
      exact (η.bondF_comm_total hψ.conserved 0 (n+1) x).symm.neg_left
    have h₂ : Commute (β•η.HZ 0 (n+1)) (-∑ i : Fin (n+1), loc i ψ) := ((η.HZ_comm_total hψ.conserved 0 (n+1)).smul_left β).neg_right
    rw [fieldEnergy,sub_eq_add_neg,imaginary_split h₂,imaginary_of_commute _ _ _ h₁]
    simp only [imaginary,weight_scale,mul_neg]
  · rw [placeAt_outside _ (by omega)]
    simp only [imaginary,Matrix.mul_zero,Matrix.zero_mul]

/-- The operators on the first sites form a filtration that the energy moves by one step. -/
theorem tower (hψ : Admissible η ψ) : ∃ b : ℝ, ∀ n : ℕ, Tower (early η β ψ n) (motion (η.HZ 0 (n+1))) (n+1) b := by
  obtain ⟨C,hC,hi⟩ := place_imaginary η (β/2)
  refine ⟨(1+C)*‖η.h‖,fun n => ⟨?_,?_,motion_skew _ (η.HZ_conjTranspose 0 (n+1)),?_,by positivity,?_⟩⟩
  · rintro j k hjk _ ⟨X,hX,rfl⟩
    exact ⟨X,hX.weaken hjk,rfl⟩
  · refine eq_top_iff.mpr fun u _ => ?_
    obtain ⟨X,rfl⟩ := rep_surjective (fieldEnergy η β ψ n) 1 u
    exact ⟨X,fun i hi => absurd hi (by have := i.isLt; omega),rfl⟩
  · rintro k _ ⟨X,hX,rfl⟩
    obtain ⟨V,hV,e⟩ := dot_split η hX
    rw [motion_rep _ _ (hψ.stationary β n).commute,← dot_apply,e]
    refine early_mem ((hV.weaken (Nat.le_succ k)).add ?_)
    split
    · have h₁ : Before (k+1) (placeAt η.h n (k-1:ℕ)) := (place_before η.h n (k-1)).weaken (by omega)
      have h₂ := hX.weaken (Nat.le_succ k)
      exact ((h₁.mul h₂).sub (h₂.mul h₁)).smul _
    · simp only [dot,LinearMap.smul_apply,LinearMap.sub_apply,LinearMap.mulLeft_apply,LinearMap.mulRight_apply,Matrix.zero_mul,Matrix.mul_zero,sub_zero,smul_zero]
      exact Avoid.zero
  · rintro k _ ⟨X,hX,rfl⟩
    obtain ⟨V,hV,e⟩ := dot_split η hX
    let B : Obs d (n+1) := if 0 < k then placeAt η.h n (k-1:ℕ) else 0
    have hB : ‖B‖ ≤ ‖η.h‖ := by
      simp only [B]
      split
      · exact placeAt_norm _ _ _
      · rw [norm_zero]; exact norm_nonneg _
    have hB' : ‖imaginary (fieldEnergy η β ψ n) (1/2) B‖ ≤ C*‖η.h‖ := by
      simp only [B]
      split
      · rw [bond_imaginary η β hψ,mul_one_div]
        exact hi n η.h (k-1)
      · simp only [imaginary,Matrix.mul_zero,Matrix.zero_mul,norm_zero]; positivity
    let R := Weighted.rep (fieldEnergy η β ψ n) 1
    have h₁ : R (dot (η.HZ 0 (n+1)) X)-(early η β ψ n k).starProjection (R (dot (η.HZ 0 (n+1)) X)) = R (dot B X)-(early η β ψ n k).starProjection (R (dot B X)) := by
      rw [e,map_add,map_add,Submodule.starProjection_eq_self_iff.mpr (early_mem hV)]
      abel
    have h₂ : ‖R (dot B X)-(early η β ψ n k).starProjection (R (dot B X))‖ ≤ ‖R (dot B X)‖ := by
      rw [← Submodule.starProjection_orthogonal_val]
      exact Submodule.norm_starProjection_apply_le _ _
    have h₃ : ‖R (dot B X)‖ ≤ (1+C)*‖η.h‖*‖R X‖ := by
      have e₁ : dot B X = Complex.I•(B*X-X*B) := rfl
      rw [e₁,map_smul,map_sub,norm_smul,Complex.norm_I,one_mul]
      refine (norm_sub_le _ _).trans ((add_le_add (Weighted.left _ _ _ _) (Weighted.right _ _ _ _)).trans ?_)
      have := mul_le_mul_of_nonneg_right hB (norm_nonneg (R X))
      have := mul_le_mul_of_nonneg_right hB' (norm_nonneg (R X))
      change ‖B‖*‖R X‖+_*‖R X‖ ≤ _
      linarith
    rw [motion_rep _ _ (hψ.stationary β n).commute,← dot_apply]
    change ‖R (dot (η.HZ 0 (n+1)) X)-(early η β ψ n k).starProjection (R (dot (η.HZ 0 (n+1)) X))‖ ≤ (1+C)*‖η.h‖*‖R X‖
    rw [h₁]
    exact h₂.trans h₃

variable {η ψ} {q : One d}

/-- The mean of a current vanishes in the free chain to the right of a cut. -/
theorem tail_current (hψ : Admissible η ψ) (hc : η.Conserves q) {n j x : ℕ} (hj : j < x) (hx : x ≤ n) : ntr (Block.tailField η β n ψ j*placeAt (η.jcur2 q) n x) = 0 := by
  let k := n-j-1
  have hk : j+1+k = n := by omega
  rw [← Block.pad_field_tail η β n ψ hk,show (x:ℤ) = ((j+1:ℕ):ℤ)+((x-j-1:ℕ):ℤ) by omega,← pad_place hk (η.jcur2 q) (Int.natCast_nonneg _),← Kpz.Rows.padL_mul (by omega),ntr_pad (by omega)]
  have h := current_mean (β:=β) hψ hc k ((x-j-1:ℕ):ℤ)
  rw [gibbs_ntr (hψ.exponent β k),div_eq_zero_iff] at h
  exact h.resolve_right (ntr_weight_ne (hψ.exponent β k) 1)

/-- The projection of a current to the operators on sites far to its left is small. -/
theorem early_current (hψ : Admissible η ψ) (hc : η.Conserves q) : ∃ C θ : ℝ, 0 ≤ C ∧ 0 < θ ∧ θ < 1 ∧ ∀ n k l : ℕ, l ≤ k → ‖(early η β ψ n (k-l)).starProjection (Weighted.rep (fieldEnergy η β ψ n) 1 (placeAt (η.jcur2 q) n ((k:ℤ)-2)))‖ ≤
    C*√(partition (fieldEnergy η β ψ n) 1).re*θ^l := by
  obtain ⟨ρ,hρ,hρ₁,h⟩ := half_line η β
  have hs : 0 < √ρ := Real.sqrt_pos.mpr hρ
  have hs₁ : √ρ < 1 := (Real.sqrt_lt_sqrt hρ.le hρ₁).trans_eq Real.sqrt_one
  refine ⟨‖η.jcur2 q‖/√ρ^2,√ρ,by positivity,hs,hs₁,fun n k l hl => ?_⟩
  have hH := hψ.exponent β n
  have hZ := partition_pos (fieldEnergy η β ψ n) 1 hH
  let R := Weighted.rep (fieldEnergy η β ψ n) 1
  let W := placeAt (η.jcur2 q) n ((k:ℤ)-2)
  let P := (early η β ψ n (k-l)).starProjection
  have hn (X : Obs d (n+1)) : ‖R X‖^2 = (gibbs (fieldEnergy η β ψ n) 1 (Xᴴ*X)).re*(partition (fieldEnergy η β ψ n) 1).re := by
    rw [gibbs_norm_sq _ _ _ hH,div_mul_cancel₀ _ hZ.ne']
    rfl
  have hW : ‖W‖ ≤ ‖η.jcur2 q‖ := placeAt_norm _ _ _
  have hq₂ : √ρ^2 ≤ 1 := pow_le_one₀ hs.le hs₁.le
  have hRW : ‖R W‖ ≤ ‖η.jcur2 q‖*√(partition (fieldEnergy η β ψ n) 1).re := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [hn,mul_pow,Real.sq_sqrt hZ.le]
    exact mul_le_mul_of_nonneg_right ((gibbs_square_le _ _ _ hH).trans (pow_le_pow_left₀ (norm_nonneg _) hW 2)) hZ.le
  by_cases hsmall : l ≤ 2
  · refine ((Submodule.norm_starProjection_apply_le _ _).trans hRW).trans ?_
    have h₁ : √ρ^2 ≤ √ρ^l := pow_le_pow_of_le_one hs.le hs₁.le hsmall
    calc _ = ‖η.jcur2 q‖/√ρ^2*√(partition (fieldEnergy η β ψ n) 1).re*√ρ^2 := by field_simp
      _ ≤ _ := by gcongr
  · by_cases hin : (k:ℤ)-2+2 ≤ n+1
    swap
    · have e : W = 0 := placeAt_outside _ (by push_cast; omega)
      change ‖P (R W)‖ ≤ _
      rw [e,map_zero,map_zero,norm_zero]
      positivity
    obtain ⟨U,hU,hU'⟩ := Submodule.starProjection_apply_mem (early η β ψ n (k-l)) (R W)
    have h₁ := h ψ hψ.conserved hψ.herm n (k-l-1) (k-2) U W (by omega) (by omega) (hU.weaken (by omega)) (by
      have := place_after (η.jcur2 q) n (k-2)
      rwa [show ((k-2:ℕ):ℤ) = (k:ℤ)-2 by omega] at this) (fun j _ hj => by
      have := tail_current β hψ hc (n:=n) (j:=j) (x:=k-2) hj (by omega)
      rwa [show ((k-2:ℕ):ℤ) = (k:ℤ)-2 by omega] at this)
    have h₂ : ⟪R U,R W⟫_ℂ = ⟪R U,R U⟫_ℂ := by
      change Weighted.rep (fieldEnergy η β ψ n) 1 U = P (R W) at hU'
      change ⟪R U,R W⟫_ℂ = ⟪Weighted.rep (fieldEnergy η β ψ n) 1 U,Weighted.rep (fieldEnergy η β ψ n) 1 U⟫_ℂ
      conv_rhs => rw [hU']
      rw [← Submodule.inner_starProjection_left_eq_right (early η β ψ n (k-l)),Submodule.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem _ _),← hU']
    have h₃ : gibbs (fieldEnergy η β ψ n) 1 (Uᴴ*W)*(partition (fieldEnergy η β ψ n) 1).re = ⟪R U,R W⟫_ℂ := by
      rw [gibbs_inner _ _ _ _ hH,div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr hZ.ne')]
      rfl
    have h₄ : ‖R U‖^2 = ‖gibbs (fieldEnergy η β ψ n) 1 (Uᴴ*W)‖*(partition (fieldEnergy η β ψ n) 1).re := by
      have h₅ : ‖⟪R U,R U⟫_ℂ‖ = ‖R U‖^2 := by rw [← inner_self_re_eq_norm,inner_self_eq_norm_sq]
      rw [← h₅,← h₂,← h₃,norm_mul,Complex.norm_real,Real.norm_of_nonneg hZ.le]
    change ‖P (R W)‖ ≤ _
    rw [show P (R W) = R U from hU'.symm]
    let Z := (partition (fieldEnergy η β ψ n) 1).re
    let G := (gibbs (fieldEnergy η β ψ n) 1 (Uᴴ*U)).re
    have hG : ‖R U‖^2 = G*Z := hn U
    have hG₀ : 0 ≤ G := by
      have h₅ : 0 ≤ G*Z := hG ▸ sq_nonneg _
      exact nonneg_of_mul_nonneg_left h₅ hZ
    have h₆ : (‖R U‖^2)^2 ≤ (‖R U‖*(‖η.jcur2 q‖*√ρ^(l-2)*√Z))^2 := by
      rw [h₄,mul_pow,mul_pow,mul_pow,mul_pow,Real.sq_sqrt hZ.le,hG,← pow_mul,mul_comm (l-2) 2,pow_mul,Real.sq_sqrt hρ.le]
      have h₇ : ‖gibbs (fieldEnergy η β ψ n) 1 (Uᴴ*W)‖^2 ≤ ρ^(l-2)*(G*‖η.jcur2 q‖^2) := by
        have h₈ : ρ^(k-2-(k-l-1)) ≤ ρ^(l-2) := pow_le_pow_of_le_one hρ.le hρ₁.le (by omega)
        refine h₁.trans ?_
        have : G*‖W‖^2 ≤ G*‖η.jcur2 q‖^2 := by gcongr
        exact mul_le_mul h₈ this (mul_nonneg hG₀ (sq_nonneg _)) (by positivity)
      calc _ ≤ ρ^(l-2)*(G*‖η.jcur2 q‖^2)*Z^2 := mul_le_mul_of_nonneg_right h₇ (sq_nonneg _)
        _ = _ := by ring
    have h₇ : ‖R U‖*‖R U‖ ≤ ‖R U‖*(‖η.jcur2 q‖*√ρ^(l-2)*√Z) := by
      have := le_of_sq_le_sq h₆ (by positivity)
      rwa [sq] at this
    have h₈ : ‖R U‖ ≤ ‖η.jcur2 q‖*√ρ^(l-2)*√Z := by
      rcases (norm_nonneg (R U)).eq_or_lt with h₀ | h₀
      · rw [← h₀]; positivity
      · exact le_of_mul_le_mul_left h₇ h₀
    refine h₈.trans ?_
    have h₉ : √ρ^(l-2) ≤ √ρ^l/√ρ^2 := by
      rw [le_div_iff₀ (by positivity),← pow_add]
      exact pow_le_pow_of_le_one hs.le hs₁.le (by omega)
    calc _ ≤ ‖η.jcur2 q‖*(√ρ^l/√ρ^2)*√Z := by gcongr
      _ = _ := by ring

section Drift
variable {ι : Type} [Fintype ι] [DecidableEq ι] (H X : Matrix ι ι ℂ)

theorem drift_rep {H₀ : Matrix ι ι ℂ} (hc : Commute H H₀) (t : ℝ) : HasDerivAt (fun s => Weighted.rep H β (drift H₀ X s)) (motion H₀ (Weighted.rep H β (drift H₀ X t))+Weighted.rep H β X) t := by
  have h := (((Weighted.rep H β).restrictScalars ℝ).toContinuousLinearMap).hasFDerivAt.comp_hasDerivAt t (drift_deriv H₀ X t)
  rw [motion_rep _ _ hc,← map_add]
  exact h

theorem deviation_rep [Nonempty ι] (hH : Hᴴ = H) (hX : gibbs H β X = 0) : ‖Weighted.rep H β X‖ = deviation H β X*√(partition H β).re := by
  have hZ := Real.sqrt_pos.mpr (partition_pos H β hH)
  rw [deviation_eq _ _ _ hH,ThermalState.centered,hX,zero_smul,sub_zero,div_mul_cancel₀ _ hZ.ne']

end Drift

/-- The time integral of a current with slowly varying weights in terms of the time integral without weights. The squares are summed over a family of weights. -/
theorem weighted_motion (hψ : Admissible η ψ) (hc : η.Conserves q) : ∃ C : ℝ, 0 < C ∧ ∀ {Y : Type} [Fintype Y] (n : ℕ) (B : Finset ℤ) (c : Y → ℤ → ℝ) (m k μ t : ℝ), B ⊆ Ico 0 (n:ℤ) → 0 ≤ m → 0 ≤ k → 0 ≤ t → 0 ≤ μ →
    (∀ x, ∑ y, c y x^2 ≤ m^2) → (∀ x, ∑ y, (c y (x+1)-c y x)^2 ≤ k^2) → (∀ s, 0 ≤ s → s ≤ t → deviation (fieldEnergy η β ψ n) 1 (drift (η.HZ 0 (n+1)) (∑ x ∈ B, placeAt (η.jcur2 q) n x) s) ≤ μ) →
      √(∑ y, deviation (fieldEnergy η β ψ n) 1 (drift (η.HZ 0 (n+1)) (∑ x ∈ B, (c y x:ℂ)•placeAt (η.jcur2 q) n x) t)^2) ≤ m*μ+C*t*k*(μ+√(B.card:ℝ)) := by
  obtain ⟨b,hT⟩ := tower η β ψ hψ
  obtain ⟨C,θ,hC,hθ,hθ₁,hd⟩ := early_current (β:=β) hψ hc
  have hsum : Summable fun m : ℕ => (m:ℝ)*θ^m := by
    simpa using summable_pow_mul_geometric_of_norm_lt_one 1 (r:=θ) (by rwa [Real.norm_of_nonneg hθ.le])
  let Θ := ∑' m : ℕ, (m:ℝ)*θ^m
  have hΘ (K : ℕ) : ∑ m ∈ range K, (m:ℝ)*θ^m ≤ Θ := hsum.sum_le_tsum _ fun _ _ => by positivity
  have hΘ₀ : 0 ≤ Θ := tsum_nonneg fun _ => by positivity
  have hb := (hT 0).nonneg
  refine ⟨2*b+C*Θ+1,by positivity,fun {Y} _ n B c m k μ t hB hm hk ht hμ h₁ h₂ h₃ => ?_⟩
  let H₀ := η.HZ 0 (n+1)
  let H := fieldEnergy η β ψ n
  have hH₀ : H₀ᴴ = H₀ := η.HZ_conjTranspose 0 (n+1)
  have hS := hψ.stationary β n
  have hH : Hᴴ = H := hS.state
  let z := √(partition H 1).re
  have hz : 0 < z := Real.sqrt_pos.mpr (partition_pos H 1 hH)
  let R := Weighted.rep H 1
  let g (x : ℤ) : ℕ := (x+2).toNat
  let v (k : ℕ) := R (placeAt (η.jcur2 q) n ((k:ℤ)-2))
  have hg (x : ℤ) (hx : x ∈ B) : ((g x:ℕ):ℤ)-2 = x := by
    have := mem_Ico.mp (hB hx)
    simp only [g]
    omega
  have hinj : Set.InjOn g B := fun x hx y hy h => by rw [← hg x hx,← hg y hy,h]
  have hv (k : ℕ) : v k ∈ early η β ψ n k := by
    refine early_mem ?_
    by_cases hk : 2 ≤ k
    · have := place_before (η.jcur2 q) n (k-2)
      rwa [show ((k-2:ℕ):ℤ) = (k:ℤ)-2 by omega,show k-2+2 = k by omega] at this
    · rw [placeAt_outside _ (by omega)]
      exact Avoid.zero
  have hj (x : ℤ) : gibbs H 1 (placeAt (η.jcur2 q) n x) = 0 := current_mean hψ hc n x
  have hmean (a : ℤ → ℂ) : gibbs H 1 (∑ x ∈ B, a x•placeAt (η.jcur2 q) n x) = 0 := by
    rw [gibbs_sum]
    exact sum_eq_zero fun x _ => by rw [gibbs_smul,hj,mul_zero]
  have hmean₁ : gibbs H 1 (∑ x ∈ B, placeAt (η.jcur2 q) n x) = 0 := by
    rw [gibbs_sum]
    exact sum_eq_zero fun x _ => hj x
  have e₁ (y : Y) : ∑ k ∈ B.image g, ((c y ((k:ℤ)-2):ℝ):ℂ)•v k = R (∑ x ∈ B, (c y x:ℂ)•placeAt (η.jcur2 q) n x) := by
    rw [sum_image hinj,map_sum]
    exact sum_congr rfl fun x hx => by simp only [v,hg x hx,map_smul]
  have e₂ : ∑ k ∈ B.image g, v k = R (∑ x ∈ B, placeAt (η.jcur2 q) n x) := by
    rw [sum_image hinj,map_sum]
    exact sum_congr rfl fun x hx => by simp only [v,hg x hx]
  have hsub : B.image g ⊆ range (n+1+1) := by
    intro k hk
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hk
    have := mem_Ico.mp (hB hx)
    simp only [g,mem_range]
    omega
  have hsource := (hT n).sources (fun y k => c y ((k:ℤ)-2)) hk (fun k => by
    have := h₂ ((k:ℤ)-2)
    simpa only [Nat.cast_add,Nat.cast_one,show ((k:ℤ)+1-2) = (k:ℤ)-2+1 by ring] using this) v hv (C:=C*z) (θ:=θ) (Θ:=Θ) (by positivity) hθ.le (fun k l hl => hd n k l hl) hΘ hsub
  simp only [e₁,e₂,card_image_of_injOn hinj] at hsource
  have h := (hT n).compare (fun y k => c y ((k:ℤ)-2)) (μ:=μ*z) hm hk ht (fun k => h₁ _) (fun k => by
    have := h₂ ((k:ℤ)-2)
    simpa only [Nat.cast_add,Nat.cast_one,show ((k:ℤ)+1-2) = (k:ℤ)-2+1 by ring] using this)
    (W:=fun s => R (drift H₀ (∑ x ∈ B, placeAt (η.jcur2 q) n x) s)) (w:=fun y s => R (drift H₀ (∑ x ∈ B, (c y x:ℂ)•placeAt (η.jcur2 q) n x) s))
    (fun s => drift_rep 1 H _ hS.commute s) (fun y s => drift_rep 1 H _ hS.commute s) (by simp only [drift_zero,map_zero]) (fun y => by simp only [drift_zero,map_zero]) (fun s hs hs' => by
      change ‖R _‖ ≤ _
      rw [deviation_rep 1 H _ hH (drift_mean H _ 1 hS.commute hmean₁ s)]
      exact mul_le_mul_of_nonneg_right (h₃ s hs hs') hz.le) hsource
  have e₃ : tot (fun y => R (drift H₀ (∑ x ∈ B, (c y x:ℂ)•placeAt (η.jcur2 q) n x) t)) = √(∑ y, deviation H 1 (drift H₀ (∑ x ∈ B, (c y x:ℂ)•placeAt (η.jcur2 q) n x) t)^2)*z := by
    rw [tot,← Real.sqrt_sq hz.le,← Real.sqrt_mul (sum_nonneg fun _ _ => sq_nonneg _),sum_mul]
    refine congrArg _ (sum_congr rfl fun y _ => ?_)
    rw [deviation_rep 1 H _ hH (drift_mean H _ 1 hS.commute (hmean _) t),mul_pow]
  rw [e₃] at h
  refine le_of_mul_le_mul_right (h.trans ?_) hz
  have h₄ : 0 ≤ t*k := mul_nonneg ht hk
  have h₅ : 0 ≤ √(B.card:ℝ) := Real.sqrt_nonneg _
  have h₆ : t*(2*b*k*(μ*z)+k*(C*z*Θ)*√(B.card:ℝ)) ≤ (2*b+C*Θ+1)*t*k*(μ+√(B.card:ℝ))*z := by
    have : 0 ≤ t*k*z*(2*b*√(B.card:ℝ)+(C*Θ+1)*μ+√(B.card:ℝ)) := by positivity
    linarith
  linarith

end Kpz.ThermalOrder
