import Kpz.ThermalCurrent.Mixing

/-!
# Choice of auxiliary sizes in the thermal average

Let \(g=r^m\) be the gain in norm in a single step. Use \(r^2g^2\)
sweeps and allow the square root of the total cost to grow by \(r^3g\).
The initial allowance absorbs the polynomial dependence on the number
of sweeps once. This gives \(m^2\) powers of \(r\) in the norm, versus
\(2m^2+O(m)\) powers in the total cost.
-/

noncomputable section
namespace Kpz.ThermalCurrent

private lemma cost_next {r g B : ℕ} (hr : 3 ≤ r) (hg : 1 ≤ g) :
    (r^2*g^2) * (r*B)^2 + B^2 ≤ (B*(r^3*g))^2 := by
  have h₁ : 1 ≤ r^4 * g^2 := Nat.one_le_iff_ne_zero.mpr (by
    have : 0 < r := by omega
    positivity)
  have h₂ : 2 ≤ r^2 := by nlinarith
  have hmul : 2 * (r^4*g^2) ≤ r^2 * (r^4*g^2) := Nat.mul_le_mul_right _ h₂
  calc
    _ = (r^4*g^2 + 1) * B^2 := by ring
    _ ≤ (r^2*(r^4*g^2)) * B^2 := Nat.mul_le_mul_right _ (by omega)
    _ = _ := by ring

private lemma one_iteration {r g B a d : ℕ} (hr : 3 ≤ r) (hg : 1 ≤ g)
    (ha : 1 ≤ a) (hab : a * (r^2*g^2)^(d+1) ≤ B) :
    r ≤ r^2*g^2 ∧ (1+2*r)*g^2 ≤ r^2*g^2 ∧
    a^2 * (r^2*g^2) ≤ (B*(r^3*g))^2 ∧
    r*B ≤ (B*(r^3*g))^2 ∧ B^2 ≤ (B*(r^3*g))^2 := by
  have hr' : 1 ≤ r := by omega
  have ha' : a ≤ B := le_trans (Nat.le_mul_of_pos_right _ (by positivity)) hab
  have hb := ha.trans ha'
  have hrl : r ≤ r^3*g := le_trans (Nat.le_self_pow (by decide : 3 ≠ 0) _)
    (Nat.le_mul_of_pos_right _ hg)
  have hb' : B ≤ B*(r^3*g) := Nat.le_mul_of_pos_right _ (by positivity)
  refine ⟨le_trans (Nat.le_self_pow (by decide : 2 ≠ 0) _)
    (Nat.le_mul_of_pos_right _ (by positivity)), Nat.mul_le_mul_right _ (by nlinarith), ?_, ?_, ?_⟩
  · rw [← mul_pow, ← mul_pow]
    apply Nat.pow_le_pow_left
    exact Nat.mul_le_mul ha' (Nat.mul_le_mul_right g (Nat.le_self_pow (by decide) _))
  · rw [Nat.mul_comm r B]
    exact le_trans (Nat.mul_le_mul_left B hrl) (Nat.le_self_pow (by decide) _)
  · exact Nat.pow_le_pow_left hb' _

variable {ι : Type} {I : ι → MeasureTheory.Measure ℝ} {R : Family I} {M L : ℝ} {d U r : ℕ}

/-- Iterate from a single local current. The proof needs only contraction
of each row, without assuming simultaneous diagonalization. -/
theorem MixedAt.iterate (mix : MixedAt R M L d U) (hM : 2 ≤ M)
    (hx : ∀ k, ‖(R.F k).x‖^2 ≤ M)
    (hr : 3 ≤ r) (hL : 0 ≤ L) (hl : L ≤ r)
    {g : ℕ} (hg : 1 ≤ g) (j : ℕ)
    (hu : ((r^2*g^2)^(d+1) * (r^3*g)^j)^2 ≤ U) :
    ∃ G : List (ℕ × ℕ), Valid G ∧
      1 + cost G ≤ ((r^2*g^2)^(d+1) * (r^3*g)^j)^2 ∧
      ∀ k, ‖R.applied G k‖^2 ≤ M / ((g^j:ℕ):ℝ)^2 := by
  have hr' : 0 < r := by omega
  induction j with
  | zero =>
    refine ⟨[], fun _ h => by simp at h, ?_, by simpa [Family.applied,prodOp] using hx⟩
    simp only [cost, List.map_nil, List.sum_nil, add_zero]
    exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  | succ j ih =>
    let a := g^j
    let N := r^2*g^2
    let B := N^(d+1) * (r^3*g)^j
    have ha : 1 ≤ a := by unfold a; exact Nat.one_le_iff_ne_zero.mpr (by positivity)
    have hab : a * N^(d+1) ≤ B := by
      rw [mul_comm]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
        (Nat.le_mul_of_pos_left _ (by positivity)) _)
    obtain ⟨hN,hgain,hau,hs,hprev⟩ := one_iteration hr hg ha hab
    rw [pow_succ (r^3*g) j, ← mul_assoc] at hu ⊢
    change (B * (r^3*g))^2 ≤ U at hu
    obtain ⟨G,hg',hcost,hsmall⟩ := ih (hprev.trans hu)
    change 1 + cost G ≤ B^2 at hcost
    have hs' : 0 < r * B := by
      unfold B N
      positivity
    have hroom : (1+cost G) * r^2 ≤ (r*B)^2 := by
      rw [mul_pow, mul_comm (r^2)]
      exact Nat.mul_le_mul_right _ hcost
    have hsize : r*a*N^(d+1) ≤ r*B := by
      rw [mul_assoc]
      exact Nat.mul_le_mul_left _ hab
    refine ⟨(r*B,N)::G, ?_, ?_, ?_⟩
    · intro p hp
      rcases List.mem_cons.mp hp with rfl|h
      · exact ⟨hs', hr'.trans_le hN⟩
      exact hg' _ h
    · rw [cost_cons, add_left_comm]
      exact le_trans (Nat.add_le_add_left hcost _) (cost_next hr hg)
    · rw [pow_succ g j]
      exact mix.step hM hg' ha hr hN hs' hL hl (hau.trans hu) (hs.trans hu)
        (hcost.trans (hprev.trans hu)) hsmall hroom hsize hgain hg

/-- The total cost is at most \(r^K\). -/
def depthPower (m d : ℕ) : ℕ := 2 * ((2*m+2)*(d+1) + (m+3)*m)

theorem MixedAt.product (m : ℕ) (mix : MixedAt R M L d (r ^ depthPower m d)) (hM : 2 ≤ M)
    (hx : ∀ k, ‖(R.F k).x‖^2 ≤ M)
    (hr : 3 ≤ r) (hL : 0 ≤ L) (hl : L ≤ r) :
    ∃ G : List (ℕ × ℕ), Valid G ∧ cost G ≤ r ^ depthPower m d ∧
      ∀ k, ‖R.applied G k‖^2 ≤ M / ((r^(m*m):ℕ):ℝ)^2 := by
  have hr' : 0 < r := by omega
  have he : ((r^2*(r^m)^2)^(d+1)*(r^3*r^m)^m)^2 = r ^ depthPower m d := by
    simp only [← pow_mul, ← pow_add, depthPower]
    congr 1
    ring
  obtain ⟨G,hg,hc,hn⟩ := mix.iterate hM hx hr hL hl
    (Nat.one_le_iff_ne_zero.mpr (by positivity : r^m ≠ 0)) m he.le
  rw [he] at hc
  rw [← pow_mul] at hn
  exact ⟨G,hg,by omega,hn⟩

end Kpz.ThermalCurrent
