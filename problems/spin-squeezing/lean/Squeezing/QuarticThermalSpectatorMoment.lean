module

public import Squeezing.QuarticThermalSpectatorGraph
public import Squeezing.QuarticThermalCurvedEnergy

@[expose] public section

/-!
# A spectator observable that distinguishes the polarized state

Let $U$ be a fixed power of the spectator Casimir divided by its maximum.
The parallel product has $U=1$, whereas in the Gibbs state of the
isotropic Hamiltonian the spectator is at infinite temperature and
$\langle U\rangle$ is at most a constant times $m^{-k}$.
-/

noncomputable section
namespace Squeezing.QuarticThermal.Spectator

open ChainOperators HybridQuench HybridCasimir HybridGibbs Conjecture GuardHilbert
open scoped InnerProductSpace

variable {N a m : ℕ} {Edge : Type*} [Fintype Edge]

theorem power_rotational {A : Op N} (h : Rotational A) (k : ℕ) :
    Rotational (A^k) := by
  refine ⟨?_,h.x.pow_left _,h.y.pow_left _,h.z.pow_left _⟩
  induction k with
  | zero => rw [pow_zero]; exact (rotational_one _).symmetric
  | succ k ih =>
    intro v w
    change ⟪(A^(k+1)) v,w⟫_ℂ = ⟪v,(A^(k+1)) w⟫_ℂ
    have hx : ⟪A ((A^k) v),w⟫_ℂ = ⟪(A^k) v,A w⟫_ℂ := h.symmetric _ _
    conv_lhs => rw [pow_succ']
    conv_rhs => rw [pow_succ]
    exact hx.trans (ih _ _)

theorem power_eigen {A : Op N} {v : Space N} {x : ℝ} (h : A v = (x:ℂ) • v) (k : ℕ) :
    (A^k) v = ((x^k:ℝ):ℂ) • v := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ',mul_apply_eq_comp,ih,map_smul,h,smul_smul,pow_succ,Complex.ofReal_mul]

def signal (a m k : ℕ) : Op (a+m) :=
  (((1/cap m:ℝ):ℂ) • blockSpin (Fin.natAdd a : Fin m → Fin (a+m)))^k

theorem signal_rotational (a m k : ℕ) : Rotational (signal a m k) :=
  power_rotational ((block_rotational _).scalar _) _

theorem signal_plus (a : ℕ) (hm : 0 < m) (k : ℕ) :
    signal a m k (plusX (a+m)) = plusX (a+m) := by
  have h : (((1/cap m:ℝ):ℂ) • blockSpin (Fin.natAdd a : Fin m → Fin (a+m))) (plusX (a+m)) =
      ((1:ℝ):ℂ) • plusX (a+m) := by
    rw [smul_apply,block_plus,smul_smul,←Complex.ofReal_mul,div_mul_cancel₀ _ (cap_pos hm).ne']
  rw [signal,power_eigen h,one_pow,Complex.ofReal_one,one_smul]

theorem signal_tensor (u : Space a) (v : Space m) {x : ℝ}
    (he : casimir m v = (x:ℂ) • v) (k : ℕ) :
    signal a m k (tensor u v) = (((x / cap m)^k:ℝ):ℂ) • tensor u v := by
  apply power_eigen
  rw [smul_apply,block_right,he]
  change ((1/cap m:ℝ):ℂ) • onRight u ((x:ℂ) • v) = _
  rw [map_smul,smul_smul,←Complex.ofReal_mul,div_mul_eq_mul_div,one_mul]
  rfl

theorem separated (hm : 0 < m) (l r : Edge → Fin a) (J : Edge → ℝ) (k : ℕ) :
    ∃ (B : OrthonormalBasis (Fin (2^a) × Fin (2^m)) ℂ (Space (a+m)))
      (E : Fin (2^a) → ℝ) (u : Fin (2^m) → ℝ),
      (∀ i, full m l r J (B i) = (E i.1:ℂ) • B i) ∧
      (∀ i, signal a m k (B i) = (u i.2:ℂ) • B i) ∧
      (∀ j, u j ∈ Set.Icc (0:ℝ) 1) ∧
      (∑ j, u j) ≤ Levels.momentConstant k/(m:ℝ)^k * (2:ℝ)^m := by
  obtain ⟨A,E,hE⟩ := eigenbasis (active m l r J) (active_rotational m l r J).symmetric
  obtain ⟨t⟩ := levels (Rotational.total_spin m) (Rotational.total_spin m) (Commute.refl _)
  obtain ⟨B,hB⟩ := tensor_basis A t.B
  refine ⟨B,E,fun j => (t.E j / cap m)^k,?_,?_,?_,t.total_moment hm k⟩
  · intro i
    rw [hB,full_tensor,hE]
    change onLeft (t.B i.2) ((E i.1:ℂ) • A i.1) = _
    rw [map_smul]
    rfl
  · intro i
    rw [hB,signal_tensor _ _ (t.hE _)]
  · intro j
    have hr := t.total_range j
    have hu := div_nonneg hr.1 (cap_pos hm).le
    exact ⟨pow_nonneg hu _,pow_le_one₀ hu ((div_le_one (cap_pos hm)).mpr hr.2)⟩

theorem full_signal (hm : 0 < m) (l r : Edge → Fin a) (J : Edge → ℝ) (k : ℕ) :
    Commute (full m l r J) (signal a m k) := by
  obtain ⟨B,E,u,hE,hu,_,_⟩ := separated hm l r J k
  apply ContinuousLinearMap.ext
  intro v
  change full m l r J (signal a m k v) = signal a m k (full m l r J v)
  rw [←B.sum_repr v]
  simp only [map_sum,map_smul,hE,hu,smul_comm (u _:ℂ) (E _:ℂ)]

theorem signal_interval (hm : 0 < m) (a k : ℕ) (v : Space (a+m)) (hv : ‖v‖=1) :
    expval (signal a m k) v ∈ Set.Icc (0:ℝ) 1 := by
  obtain ⟨B,E,u,hE,hu,hb,_⟩ := separated hm (a:=a) (Edge:=Empty)
    (fun e => e.elim) (fun e => e.elim) (fun e => e.elim) k
  rw [diagonal_form B (fun i => u i.2) hu]
  refine ⟨Finset.sum_nonneg (fun i _ => mul_nonneg (hb i.2).1 (sq_nonneg _)),?_⟩
  have hs := B.sum_sq_norm_inner_right v
  rw [hv,one_pow] at hs
  exact (Finset.sum_le_sum (fun i _ => mul_le_of_le_one_left
    (sq_nonneg _) (hb i.2).2)).trans_eq hs

/-- The isotropic temperature and the active Hamiltonian do not enter
the spectator moment bound. -/
theorem signal_gibbs (hm : 0 < m) (l r : Edge → Fin a) (J : Edge → ℝ) (k : ℕ) (β : ℝ) :
    gibbs (full m l r J) (signal a m k) β ≤ Levels.momentConstant k/(m:ℝ)^k := by
  obtain ⟨B,E,u,hE,hu,_,ht⟩ := separated hm l r J k
  rw [gibbs_diagonal _ _ _ B (fun i => E i.1) hE]
  have hf (i : Fin (2^a) × Fin (2^m)) : expval (signal a m k) (B i) = u i.2 :=
    level_expval _ _ _ (B.norm_eq_one i) (hu i)
  simp_rw [hf]
  let : NeZero (2^a) := ⟨by positivity⟩
  let : NeZero (2^m) := ⟨by positivity⟩
  rw [div_le_iff₀ (Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty),
    Fintype.sum_prod_type,Fintype.sum_prod_type,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  simp only [←Finset.mul_sum,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]
  exact (mul_le_mul_of_nonneg_left ht (Real.exp_pos _).le).trans_eq (by ring)

end Squeezing.QuarticThermal.Spectator
