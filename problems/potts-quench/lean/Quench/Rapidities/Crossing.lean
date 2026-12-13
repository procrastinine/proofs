module

public import Quench.Rapidities.Filling

/-!
# Strict crossing and confinement of every tested height
-/

@[expose] public section
noncomputable section

open Finset Filter Set Topology Real MeasureTheory
namespace Quench.Bethe

variable {n : ℕ} {c x y a b m : ℝ} {u : Fin n → ℝ} {z ξ K R : ℝ → ℝ}

theorem tail_pos (x : ℝ) : 0 < tail x := by
  rw [← density_tail_eq,density_tail]
  exact div_pos (arctan_pos.mpr (exp_pos _)) pi_pos

theorem tail_top : Tendsto tail atTop (𝓝 0) := by
  rw [← sub_self (1/4:ℝ)]
  exact cumulative_top.const_sub _

theorem tail_anti : Antitone tail := by
  have h : StrictMono cumulative := strictMono_of_deriv_pos fun x => by
    rw [(cumulative_deriv x).deriv];exact density_pos _
  exact fun _ _ hxy => sub_le_sub_left (h.monotone hxy) _

namespace Side

variable {L dy : ℝ} (s : Side R L b m x y dy) (hp : PositiveSmoothing R)

include s hp

theorem floor : L*cumulative x - b*m ≤ y := by
  obtain ⟨W,_,hw,h,_⟩ := s.witness
  have hn : 0 ≤ ∫ t, R (x-t)*W t := integral_nonneg fun t => mul_nonneg (hp.nonneg _) (hw t).1
  linarith

theorem confine (hb : 0 < b) (hm : m ≤ 1/2) (hy : y ≤ L/4-b) :
    b/2 ≤ L*tail x := by
  unfold tail
  nlinarith [s.floor hp,mul_le_mul_of_nonneg_left hm hb.le]

theorem outer (hL : 0 ≤ L) (hb : 0 < b) (hm : m ≤ 1/2) :
    -L/4-b < y := by
  have hu := tail_pos (-x)
  rw [tail,cumulative_neg] at hu
  nlinarith [s.floor hp,mul_le_mul_of_nonneg_left hm hb.le,mul_nonneg hL hu.le]

theorem positive (hL : 1 < L) (hx : 0 ≤ x) (hb : 0 < b) (hm : m ≤ 1/2)
    (hy : y ≤ L/4-b) : 0 < dy := by
  obtain ⟨P,rfl,hi,hp',hp₀,hp₁⟩ := hp
  obtain ⟨W,hw,hw₁,h,hd⟩ := s.witness
  rw [hd]
  refine slope_smoothed hi hp' hp₀ hp₁ hw hw₁ hL hx ?_
  rw [h,tail]
  nlinarith [mul_le_mul_of_nonneg_left hm hb.le]

end Side

theorem quantum_interval (j : Fin n) :
    -(n:ℝ)/2 + 1/2 ≤ quantum j ∧ quantum j ≤ n/2 - 1/2 := by
  have hn : (j.val:ℝ)+1 ≤ n := by exact_mod_cast j.isLt
  unfold quantum
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) j.val]

namespace CriticalKernel

variable (g : CriticalKernel ξ K R m) (hp : PositiveSmoothing R) (h : Filled ξ K R u z c)

include g hp h

theorem outer (hc : |c| < 1/2) (x : ℝ) :
    -(n:ℝ)/2-(1/2-c) < z x ∧ z x < n/2+(1/2+c) := by
  obtain ⟨hl,hr⟩ := abs_lt.mp hc
  have h₁ := (g.right h hc.le x).outer hp (by positivity) (by linarith) (g.half hp)
  have h₂ := (g.left h hc.le x).outer hp (by positivity) (by linarith) (g.half hp)
  constructor <;> linarith

/-- At any tested height, including the last, the phase is strictly increasing
to first order. No assumption on its derivative away from these heights is used. -/
theorem crossing (hc : |c| < 1/2) {j : Fin n}
    (he : z x = quantum j + c) : 0 < deriv z x := by
  have hn : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n from Nat.succ_le_of_lt j.pos)
  have hL : 1 < 2*(n:ℝ) := by linarith
  obtain ⟨hl,hr⟩ := abs_lt.mp hc
  obtain ⟨h₁,h₂⟩ := quantum_interval j
  rcases le_total 0 x with hx|hx
  · exact (g.right h hc.le x).positive hp hL hx (by linarith) (g.half hp) (by linarith)
  exact (g.left h hc.le x).positive hp hL (by linarith) (by linarith)
    (g.half hp) (by linarith)

theorem confine (hc : |c| < 1/2) (j : Fin n) :
    (1/2-|c|)/2 ≤ 2*(n:ℝ)*tail |u j| := by
  obtain ⟨hl,hr⟩ := abs_lt.mp hc
  obtain ⟨h₁,h₂⟩ := quantum_interval j
  rcases le_total 0 (u j) with hx|hx
  · rw [abs_of_nonneg hx]
    have h' := (g.right h hc.le (u j)).confine hp (by linarith) (g.half hp)
      (by rw [h.root];linarith)
    linarith [le_abs_self c]
  rw [abs_of_nonpos hx]
  have h' := (g.left h hc.le (u j)).confine hp (by linarith) (g.half hp)
    (by rw [h.root];linarith)
  linarith [neg_le_abs c]

end CriticalKernel

/-- Uniform confinement on each compact twist interval for a fixed size,
independently of the scattering parameter. -/
theorem compact_roots (n : ℕ) {d : ℝ} (hd : d < 1/2) :
    ∃ A : ℝ, ∀ {ξ K R : ℝ → ℝ} {m c : ℝ} {u : Fin n → ℝ} {z},
      CriticalKernel ξ K R m → PositiveSmoothing R → Filled ξ K R u z c → |c| ≤ d →
        ∀ j, |u j| < A := by
  have ht : Tendsto (fun x => 2*(n:ℝ)*tail x) atTop (𝓝 0) := by
    simpa only [mul_zero] using tail_top.const_mul (2*(n:ℝ))
  obtain ⟨A,hA⟩ := eventually_atTop.mp (ht.eventually
    (gt_mem_nhds (show 0 < (1/2-d)/2 by linarith)))
  refine ⟨A,fun {_ _ _ _ _ _ _} g hp h hc j => ?_⟩
  by_contra! h'
  have he := hA _ h'
  have hu := g.confine hp h (hc.trans_lt hd) j
  linarith

end Quench.Bethe
end
