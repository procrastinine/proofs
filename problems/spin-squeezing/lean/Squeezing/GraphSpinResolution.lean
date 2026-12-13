module

public import Squeezing.GraphSpin
public import Squeezing.QuarticThermalCurved
public import Squeezing.FieldGroundCentral

@[expose] public section

/-!
# Resolution of the identity by spin sectors

Every joint eigenspace of the Casimir and a rotational invariant
has a highest charge. At this charge the raising intensity vanishes,
so the charge determines the total spin. This argument treats odd
and even numbers of qubits in the same way.
-/

noncomputable section
namespace Squeezing.GraphSpin
open ChainOperators Exchange HybridCasimir HybridGibbs GuardHilbert

variable {N l : ℕ} {K : Op N}

theorem highest (s : QuarticThermal.Levels (casimir N) K) (i : Fin (2^N)) :
    ∃ a : Fin (2^N), s.E a = s.E i ∧ s.b a = s.b i ∧
      0 ≤ s.m a ∧ s.E i = s.m a*(s.m a+1) := by
  let T := Finset.univ.filter (fun k => s.E k = s.E i ∧ s.b k = s.b i)
  have hi : i ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl,rfl⟩
  obtain ⟨a,ha,hmax⟩ := Finset.exists_max_image T s.m ⟨i,hi⟩
  obtain ⟨he,hb⟩ := (Finset.mem_filter.mp ha).2
  have hr : s.r a = 0 := by
    rw [←s.d.row]
    apply Finset.sum_eq_zero
    intro j _
    by_contra hj
    obtain ⟨he',hm,_⟩ := s.d.jump a j hj
    have hm' : s.m j ≤ s.m a := hmax j (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,he'.trans he,(s.fixed a j hj).trans hb⟩)
    linarith
  have h0 : 0 ≤ s.m a := by
    have h : 0 ≤ s.r a + 2*s.m a := s.d.col_nonneg a
    linarith
  have ht := (level_expval _ _ _ (s.B.norm_eq_one a) (s.hE a)).symm.trans (s.casimir a)
  exact ⟨a,he,hb,h0,by nlinarith⟩

theorem sector_label (s : QuarticThermal.Levels (casimir N) K) (i : Fin (2^N)) :
    ∃ l : ℕ, 2*l ≤ N ∧ s.E i = value N l := by
  obtain ⟨a,_,_,h0,he⟩ := highest s i
  obtain ⟨x,hx⟩ := FieldGround.actual_charge (s.hm a) (s.B.norm_eq_one a)
  obtain ⟨k,hk⟩ := FieldGround.charge_difference (fun _ => true) x
  have ht : SpinBath.bathCharge (n:=N) (fun _ => true) = (N:ℝ) := by
    simp [SpinBath.bathCharge]
  rw [ht,hx] at hk
  have hh := (le_abs_self _).trans (s.charge_cap a)
  have hp : 0 ≤ k := by exact_mod_cast (show (0:ℝ) ≤ k by linarith)
  have hc : (k.toNat : ℝ) = (k:ℝ) := by exact_mod_cast Int.toNat_of_nonneg hp
  refine ⟨k.toNat,?_,?_⟩
  · exact_mod_cast (show 2*(k.toNat:ℝ) ≤ N by linarith)
  rw [value,spin,hc,show (N:ℝ)/2-k = s.m a by linarith,he]

private theorem by_levels {A B : Op N} (h : ∀ (k : ℕ), 2*k ≤ N → ∀ x : Space N,
    casimir N x = (value N k:ℂ) • x → A x = B x) : A = B := by
  obtain ⟨s⟩ := QuarticThermal.levels (Rotational.total_spin N)
    (Rotational.total_spin N) (Commute.refl _)
  have hb (i : Fin (2^N)) : A (s.B i) = B (s.B i) := by
    obtain ⟨k,hk,he⟩ := sector_label s i
    exact h k hk (s.B i) (by rw [s.hE,he])
  apply ContinuousLinearMap.ext
  intro v
  rw [←s.B.sum_repr v]
  simp only [map_sum,map_smul,hb]

theorem P_sum (N : ℕ) : ∑ l ∈ Finset.range (N+1), P N l = (1:Op N) := by
  apply by_levels
  intro k hk x hx
  rw [sum_apply,Finset.sum_eq_single k,P_fixes hk hx]
  · rfl
  · intro j _ hj
    rcases le_or_gt (2*j) N with h|h
    · exact P_kills hx (fun h' => hj (value_inj h hk h'))
    rw [P_zero h]
    rfl
  intro h
  exact False.elim (h (Finset.mem_range.mpr (by omega)))

theorem P_expand (x : Space N) : ∑ l ∈ Finset.range (N+1), P N l x = x := by
  rw [←sum_apply,P_sum]
  rfl

theorem P_commute (l : ℕ) {C : Op N} (h : Commute (casimir N) C) : Commute (P N l) C := by
  by_cases hl : 2*l ≤ N
  · unfold Commute SemiconjBy
    apply by_levels
    intro k hk x hx
    have hc : casimir N (C x) = (value N k:ℂ) • C x := by
      change (casimir N*C) x = _
      rw [h.eq,mul_apply_eq_comp,hx,map_smul]
    change P N l (C x) = C (P N l x)
    by_cases he : l = k
    · subst k
      rw [P_fixes hl hx,P_fixes hl hc]
    have hn : value N l ≠ value N k := fun he' => he (value_inj hl hk he')
    rw [P_kills hx hn,P_kills hc hn,map_zero]
  rw [P_zero (not_le.mp hl)]
  exact Commute.zero_left _

theorem P_casimir (N l : ℕ) : P N l * casimir N = (value N l:ℂ) • P N l :=
  (P_commute l (Commute.refl (casimir N))).eq.trans (casimir_P N l)

end Squeezing.GraphSpin
