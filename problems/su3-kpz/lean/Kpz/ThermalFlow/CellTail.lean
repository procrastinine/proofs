import Kpz.ThermalFlow.CellWindows
import Kpz.ThermalRegister.FixedBuffer

/-!
# Restricting a packet family to a tail of widths

All the estimates are asymptotic in the width. To index the
construction by positive integers, repeat the first admissible
probe finitely many times. This changes only the constants in the
register bound.
-/

noncomputable section

open Matrix Finset Filter Topology Kpz.Lax Kpz.Rows Kpz.Setting Kpz.CurrentBound
open Kpz.LaxFamily Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.Yangian
open Kpz.ThermalState Kpz.ThermalState.Block Kpz.ThermalCurrent Kpz.ThermalRegister
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Kronecker InnerProductSpace

namespace Kpz.ThermalFlow

variable {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]
    {d N n : ℕ} [NeZero d] {G : LieAlg N} {A : Rep G α}
    {η : Bond d} {β : ℝ} {R : Gate α d} {v : Fin N → ℝ} {q : One d}
    {U : Fin N → One d}

open Kpz.Yangian.Cells

variable {ι : ℕ → Type} [∀ s, Fintype (ι s)] [∀ s, DecidableEq (ι s)] [∀ s, Nonempty (ι s)]
    {A₀ : ∀ s, Rep G (ι s)} {R₀ : ∀ s, 1 ≤ s → Gate (ι s) d}
    {m : ℕ} [NeZero m] {V : Rep G (Fin d)} {ξ : Bond (d^m)}


open Real

private theorem floor_decay {K : ℝ} {P : ℕ} (hK : 0 < K) (u : ℕ) (hu : 1 ≤ u) :
    ∃ K' : ℝ, 0 < K' ∧ ∀ s : ℕ, 1 ≤ s → ∀ f : ℕ → ℝ,
      BufferDecay K P (max s u) f → BufferDecay K' P s f := by
  have hu' : 1 ≤ (u:ℝ) := by exact_mod_cast hu
  have hl : 0 < log (2*(u:ℝ)) := log_pos (by linarith)
  have hl' : 0 < log 2 := log_pos (by norm_num)
  let K' := max K (max (K*u^P) (K*u^2*log (2*u)/log 2))
  have hk : K ≤ K' := le_max_left ..
  have hk' := hK.trans_le hk
  refine ⟨K',hk',fun s hs f h => ?_⟩
  rcases le_total u s with hus | hsu
  · rw [max_eq_left hus] at h
    exact raise_buffer h hs hK hk le_rfl
  rw [max_eq_right hsu] at h
  have hs' : 1 ≤ (s:ℝ) := by exact_mod_cast hs
  have hls : 0 < log (2*(s:ℝ)) := log_pos (by linarith)
  have hscale : K*u^2 * log (2*u) ≤ K'*s^2 * log (2*s) := by
    calc
      _ ≤ K' * log 2 := (div_le_iff₀ hl').mp ((le_max_right ..).trans (le_max_right ..))
      _ ≤ _ := mul_le_mul (le_mul_of_one_le_right hk'.le (one_le_pow₀ hs'))
        (log_le_log (by norm_num) (by linarith)) hl'.le (by positivity)
  intro k
  refine (h k).trans (mul_le_mul ?_ ?_ (exp_pos _).le (by positivity))
  · calc
      _ ≤ K * ((u:ℝ) * (s + ((k:ℝ)+1)))^P := by
        gcongr
        nlinarith [Nat.cast_nonneg (α:=ℝ) k]
      _ ≤ _ := by
        rw [mul_pow,← mul_assoc]
        exact mul_le_mul_of_nonneg_right ((le_max_left ..).trans (le_max_right ..))
          (by positivity)
  exact exp_le_exp.mpr (neg_le_neg (div_le_div_of_nonneg_left (by positivity)
    (by positivity) hscale))

private lemma shift {s t : ℕ} (P : ∀ n : ℕ, 1 ≤ n → Prop)
    (h : ∀ hs, P s hs) (he : t = s) (ht : 1 ≤ t) : P t ht := by
  subst t
  exact h ht

theorem packets_of_tail (g : GibbsLimit ξ β) (hc : ∀ i, ξ.Conserves (cellSpin (V.T i) m))
    (hq : ξ.Conserves (cellSpin (V.act v) m))
    (hp : 0 < g.susceptibility (cellSpin (V.act v) m))
    (hr : ∀ s hs, Rotates (R₀ s hs) (A₀ s) V)
    (hl : SingletonLoss η β V v A₀ R₀)
    (hT : ∃ B : ℝ, 0 ≤ B ∧ ∀ s hs, ∃ T : Train ξ (cellGate (R₀ s hs) m), T.B * s ≤ B)
    (hm : ∀ s t hs ht n (X : Obs d n),
      (R₀ s hs).TcU ((R₀ t ht).TcU X) = (R₀ t ht).TcU ((R₀ s hs).TcU X))
    (hbuf : ∃ K : ℝ, ∃ P : ℕ, 0 < K ∧ ∀ᶠ s in atTop, ∀ hs,
      BufferDecay K P s (weightedStep ξ β (cellGate (R₀ s hs) m)) ∧
      BufferDecay K P s (reverseWeight ξ β (cellGate (R₀ s hs) m)))
    (hi : ∃ C θ : ℝ, ∃ p : ℕ, 0 ≤ C ∧ 0 ≤ θ ∧ θ < 1 ∧
      ∀ᶠ s : ℕ in atTop, ∀ hs,
        InsideBound ξ β (cellSpin (V.act v) m) (cellGate (R₀ s hs) m) s C θ p)
    (ho : ∃ D : ℝ, ∃ e : ℕ, 0 ≤ D ∧ ∀ᶠ s : ℕ in atTop, ∀ hs,
      Exterior ξ β (cellSpin (V.act v) m) (cellGate (R₀ s hs) m) s D e) :
    g.PhysicalPackets (cellSpin (V.act v) m) := by
  obtain ⟨K,P,hK,h⟩ := hbuf
  obtain ⟨u,hu⟩ := eventually_atTop.1 (h.and (eventually_ge_atTop 1))
  obtain ⟨K',hk,hfloor⟩ := floor_decay hK u (hu u le_rfl).2
  let index (s : ℕ) := max s u
  have hu' (s : ℕ) : u ≤ index s := le_max_right ..
  have ht (s : ℕ) : s ≤ index s := le_max_left ..
  have hn (s : ℕ) : 1 ≤ index s := (hu u le_rfl).2.trans (hu' s)
  let R' := fun (s : ℕ) (_ : 1 ≤ s) => R₀ (index s) (hn s)
  refine packets (ι:=fun s => ι (index s)) (A₀:=fun s => A₀ (index s)) (R₀:=R')
    (η:=η) g hc hq hp (fun s _ => hr _ _) ?_ ?_
    (fun _ _ _ _ => hm _ _ _ _) ⟨K',P,hk,fun s hs => ?_⟩ ?_ ?_
  · obtain ⟨c,Z,hc,hl⟩ := hl
    refine ⟨c,Z,hc,?_⟩
    filter_upwards [hl,eventually_ge_atTop u] with s hs hu
    intro _
    exact shift (fun i e => Nonempty (SpinInput η V v (A₀ i) (R₀ i e)) ∧
      ‖(A₀ i).act v‖ ≤ Z*s ∧
      c ≤ (s:ℝ)^2 * (1 - ‖through η β (R₀ i e) ((A₀ i).act v) 0‖^2))
      hs (max_eq_left hu) (hn s)
  · obtain ⟨B,hB,hT⟩ := hT
    refine ⟨B,hB,fun s hs => ?_⟩
    obtain ⟨T,ht'⟩ := hT (index s) (hn s)
    refine ⟨T,?_⟩
    rcases le_total 0 T.B with h' | h'
    · exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (ht _)) h').trans ht'
    exact (mul_nonpos_of_nonpos_of_nonneg h' (by positivity)).trans hB
  · have hb := (hu (index s) (hu' s)).1 (hn s)
    exact ⟨hfloor s hs _ hb.1,hfloor s hs _ hb.2⟩
  · obtain ⟨C,θ,p,hC,hθ,hθ',hi⟩ := hi
    refine ⟨C,θ,p,hC,hθ,hθ',?_⟩
    filter_upwards [hi,eventually_ge_atTop u] with s hs hu
    intro _
    exact shift (fun i e => InsideBound ξ β (cellSpin (V.act v) m)
      (cellGate (R₀ i e) m) s C θ p) hs (max_eq_left hu) (hn s)
  obtain ⟨D,e,hD,ho⟩ := ho
  refine ⟨D,e,hD,?_⟩
  filter_upwards [ho,eventually_ge_atTop u] with s hs hu
  intro _
  exact shift (fun i hi => Exterior ξ β (cellSpin (V.act v) m)
    (cellGate (R₀ i hi) m) s D e) hs (max_eq_left hu) (hn s)

end Kpz.ThermalFlow
