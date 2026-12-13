module

public import Squeezing.GraphSpinSinglet
public import Squeezing.QuarticThermalCurvedEnergy

@[expose] public section

/-!
# Signed exchange controlled by the total spin deficit

A rotational invariant can be evaluated at the highest charge
in each joint eigenspace of the invariant and the Casimir. At that
charge the number of down spins equals the spin deficit. Thus the
largest weighted degree bounds the full exchange operator, even on
vectors that are superpositions of different spin sectors.
-/

noncomputable section
namespace Squeezing.GraphSpin
open ChainOperators HybridCasimir HybridGibbs GuardHilbert Axial
open scoped InnerProductSpace

variable {N k : ℕ} {Edge : Type*} [Fintype Edge]
    {l r : Edge → Fin N} {J : Edge → ℝ} {A B : ℝ}

theorem rotational_commute {K : Op N} (h : Rotational K) : Commute (casimir N) K :=
  (((h.x.pow_right 2).add_right (h.y.pow_right 2)).add_right (h.z.pow_right 2)).symm

theorem rotational_form {K : Op N} (h : Rotational K) (v : Space N) :
    expval K v = ∑ k ∈ Finset.range (N+1), expval K (P N k v) := by
  have ht := congrArg (fun x => ⟪x,K v⟫_ℂ) (P_expand v)
  rw [sum_inner] at ht
  rw [expval,←ht,Complex.re_sum]
  apply Finset.sum_congr rfl
  intro k _
  have he : P N k (K (P N k v)) = P N k (K v) := by
    change (P N k*K*P N k) v = (P N k*K) v
    rw [←(P_commute k (rotational_commute h)).symm.eq,mul_assoc,P_idem]
  rw [expval,P_hermitian,P_hermitian,he]

theorem top_network (hb : ∀ i, degree l r (fun e => max (J e) 0) i ≤ B)
    (s : QuarticThermal.Levels (casimir N) (network l r J)) (i : Fin (2^N))
    (hk : 2*k ≤ N) (he : s.E i = value N k) : s.b i ≤ B*k := by
  obtain ⟨a,_,ha,h0,hq⟩ := highest s i
  have hm : s.m a = spin N k := by
    have ht := spin_nonneg hk
    unfold value at he
    have hh : (s.m a-spin N k)*(s.m a+spin N k+1) = 0 := by nlinarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_right (by linarith))
  let f := fun m : ℝ => (N:ℝ)/2-m
  have hf := level_expval _ _ _ (s.B.norm_eq_one a) (profile_eigen f (s.hm a))
  have hs := down_bound hb (s.B a)
  rw [level_expval _ _ _ (s.B.norm_eq_one a) (s.hb a),ha,
    ←QuarticThermal.profile_form f,hf,hm] at hs
  simpa only [f,spin,sub_sub_cancel] using hs

theorem network_sector_upper (hb : ∀ i, degree l r (fun e => max (J e) 0) i ≤ B)
    (k : ℕ) (v : Space N) :
    expval (network l r J) (P N k v) ≤ B*k*‖P N k v‖^2 := by
  by_cases hk : 2*k ≤ N
  · obtain ⟨s⟩ := QuarticThermal.levels (Rotational.total_spin N) (network_rotational l r J)
      (rotational_commute (network_rotational l r J))
    rw [QuarticThermal.diagonal_form s.B s.b s.hb,←s.B.sum_sq_norm_inner_right,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    by_cases he : s.E i = value N k
    · exact mul_le_mul_of_nonneg_right (top_network hb s i hk he) (sq_nonneg _)
    rw [inner_zero (s.hE i) (P_level N k v) he]
    simp
  simp [P_zero (not_le.mp hk),expval]

theorem network_sector (ha : ∀ i, degree l r (fun e => max (-J e) 0) i ≤ A)
    (hb : ∀ i, degree l r (fun e => max (J e) 0) i ≤ B) (k : ℕ) (v : Space N) :
    -A*k*‖P N k v‖^2 ≤ expval (network l r J) (P N k v) ∧
      expval (network l r J) (P N k v) ≤ B*k*‖P N k v‖^2 := by
  refine ⟨?_,network_sector_upper hb k v⟩
  have h := network_sector_upper (J := fun e => -J e) ha k v
  rw [network_form] at h ⊢
  simp only [neg_mul,Finset.sum_neg_distrib] at h ⊢
  exact neg_le.mp h

theorem network_bounds (ha : ∀ i, degree l r (fun e => max (-J e) 0) i ≤ A)
    (hb : ∀ i, degree l r (fun e => max (J e) 0) i ≤ B) (v : Space N) :
    -A*(∑ k ∈ Finset.range (N+1), (k:ℝ)*‖P N k v‖^2) ≤ expval (network l r J) v ∧
      expval (network l r J) v ≤ B*(∑ k ∈ Finset.range (N+1), (k:ℝ)*‖P N k v‖^2) := by
  rw [rotational_form (network_rotational l r J),Finset.mul_sum,Finset.mul_sum]
  simp only [←mul_assoc]
  exact ⟨Finset.sum_le_sum (fun k _ => (network_sector ha hb k v).1),
    Finset.sum_le_sum (fun k _ => (network_sector ha hb k v).2)⟩

end Squeezing.GraphSpin
