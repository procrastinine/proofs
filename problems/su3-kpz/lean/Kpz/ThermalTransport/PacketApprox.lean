import Kpz.ThermalTransport.Bidirectional
import Kpz.ThermalTransport.LocalTest
import Kpz.Rows.Products

/-!
# Accumulating packet errors along products

We charge a sweep of size s by s². Each unit of cost buys a fixed
number of additional sites in the support and incurs a fixed packet
error. The local witnesses may be required to retain a prescribed
property that is closed under averages, such as covariance under the
physical symmetry.
-/

noncomputable section
open Filter Kpz.Setting Kpz.Yangian Kpz.ThermalCurrent
open scoped Topology InnerProduct

namespace Kpz.ThermalTransport.GibbsLimit

variable {d : ℕ} [NeZero d] {η : Bond d} {β : ℝ}
    {G : GibbsLimit η β} {q : One d} {S : Set (Loc d)}
    {M ε : ℝ} {L U B D N t : ℕ} {x : G.form.H} {A : G.form.H →L[ℂ] G.form.H}

def AverageClosed (S : Set (Loc d)) : Prop :=
  ∀ (N : ℕ), 1 ≤ N → ∀ v : ℕ → Loc d, (∀ i < N, v i ∈ S) →
    (N:ℂ)⁻¹ • ∑ i ∈ Finset.range N, v i ∈ S

theorem averageClosed_univ : AverageClosed (Set.univ : Set (Loc d)) := fun _ _ _ _ => Set.mem_univ _

def PacketApprox (G : GibbsLimit η β) (S : Set (Loc d)) (M ε : ℝ) (L B : ℕ)
    (x : G.form.H) : Prop :=
  ∃ v ∈ S, Test (1+B*L) M v ∧ ∀ p W,
    ‖G.equilibrium.packet p W (x-G.form.embed v)‖ ≤ B*ε

/-- One channel acting on an exact local input. -/
def LocalStep (G : GibbsLimit η β) (S : Set (Loc d)) (M ε : ℝ) (L U t : ℕ)
    (A : G.form.H →L[ℂ] G.form.H) : Prop :=
  ∀ B : ℕ, B+t ≤ U → ∀ v ∈ S, Test (1+B*L) M v →
    ∃ w ∈ S, Test (1+(B+t)*L) M w ∧ ∀ p W,
      ‖G.equilibrium.packet p W (A (G.form.embed v) - G.form.embed w)‖ ≤ t*ε

namespace PacketApprox

theorem start {v : Loc d} (hS : v ∈ S) (hv : Test 1 M v) :
    G.PacketApprox S M ε L 0 (G.form.embed v) :=
  ⟨v,hS,by simpa using hv,fun _ _ => by simp⟩

theorem mono (h : G.PacketApprox S M ε L B x) (hε : 0 ≤ ε) (hle : B ≤ D) :
    G.PacketApprox S M ε L D x := by
  obtain ⟨v,hv,hb,he⟩ := h
  exact ⟨v,hv,hb.grow (by gcongr),fun p W =>
    (he p W).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hle) hε)⟩

theorem average (hN : 1 ≤ N) (hs : AverageClosed S) {f : ℕ → G.form.H}
    (h : ∀ i < N, G.PacketApprox S M ε L B (f i)) :
    G.PacketApprox S M ε L B ((N:ℂ)⁻¹ • ∑ i ∈ Finset.range N, f i) := by
  unfold PacketApprox at h
  choose! v hv using h
  refine ⟨_,hs N hN v (fun i hi => (hv i hi).1),
    Test.average hN (fun i hi => (hv i hi).2.1),fun p W => ?_⟩
  have hN' : 0 < (N:ℝ) := by exact_mod_cast hN
  rw [map_smul,map_sum,← smul_sub,← Finset.sum_sub_distrib,map_smul,map_sum,norm_smul,
    norm_inv,Complex.norm_natCast,inv_mul_le_iff₀ hN']
  exact (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun i hi =>
    (hv i (Finset.mem_range.mp hi)).2.2 p W)).trans_eq
      (by rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]))

theorem step (h : G.PacketApprox S M ε L B x) (hs : G.LocalStep S M ε L U t A)
    (hc : ‖A‖ ≤ 1) (hm : ∀ m y, G.form.T m (A y) = A (G.form.T m y))
    (hu : B+t ≤ U) : G.PacketApprox S M ε L (B+t) (A x) := by
  obtain ⟨v,hv,hb,he⟩ := h
  obtain ⟨w,hw,ha,hd⟩ := hs B hu v hv hb
  refine ⟨w,hw,ha,fun p W => ?_⟩
  rw [show A x-G.form.embed w = A (x-G.form.embed v) +
    (A (G.form.embed v)-G.form.embed w) by rw [map_sub,sub_add_sub_cancel],
    map_add,G.equilibrium.packet_commute p W hm,Nat.cast_add,add_mul]
  exact (norm_add_le _ _).trans (add_le_add
    ((norm_apply_le_of_norm_le_one A hc _).trans (he _ _)) (hd _ _))

theorem power (h : G.PacketApprox S M ε L B x) (hs : G.LocalStep S M ε L U t A)
    (hc : ‖A‖ ≤ 1) (hm : ∀ m y, G.form.T m (A y) = A (G.form.T m y))
    (hu : B+N*t ≤ U) : G.PacketApprox S M ε L (B+N*t) ((A^N) x) := by
  induction N with
  | zero => simpa using h
  | succ n ih =>
    rw [Nat.succ_mul,← Nat.add_assoc] at hu ⊢
    rw [pow_succ',mul_apply_eq_comp]
    exact (ih (by omega)).step hs hc hm hu

theorem fejer (h : G.PacketApprox S M ε L B x) (hs : G.LocalStep S M ε L U t A)
    (hc : ‖A‖ ≤ 1) (hm : ∀ m y, G.form.T m (A y) = A (G.form.T m y))
    (hN : 1 ≤ N) (hS : AverageClosed S) (hε : 0 ≤ ε)
    (hu : B+N*t ≤ U) : G.PacketApprox S M ε L (B+N*t) (Kpz.fejer A N x) := by
  rw [Rows.fejer_apply]
  refine average hN hS (fun i hi => ?_)
  have hle : B+i*t ≤ B+N*t := by gcongr
  exact (h.power hs hc hm (hle.trans hu)).mono hε hle

end PacketApprox

namespace PhysicalCut

variable (R : ℕ → G.PhysicalCut q)

/-- Sufficient bounds on the single-sweep approximations. Only sizes
that can actually occur in a list of cost at most U are needed. -/
def StepBounds (S : Set (Loc d)) (M ε : ℝ) (L U : ℕ) : Prop :=
  ∀ s : ℕ, 1 ≤ s → s^2 ≤ U →
    G.LocalStep S M ε L U (s^2) (R s).T ∧ G.LocalStep S M ε L U (s^2) ((R s).T†)

variable {R}

namespace StepBounds

variable (h : StepBounds R S M ε L U) (hS : AverageClosed S) (hε : 0 ≤ ε)
include h hS hε

theorem forward (P : List (ℕ × ℕ)) (hp : Valid P) (hu : B+cost P ≤ U)
    (hx : G.PacketApprox S M ε L B x) :
    G.PacketApprox S M ε L (B+cost P) (prodOp (operator R) P x) := by
  induction P with
  | nil => simpa [prodOp,cost] using hx
  | cons p P ih =>
    obtain ⟨hs,hn⟩ := hp p List.mem_cons_self
    have he : cost (p::P) = p.2*p.1^2 + cost P := by simp [cost]
    rw [he] at hu ⊢
    have hl : p.1^2 ≤ p.2*p.1^2 := Nat.le_mul_of_pos_left _ hn
    have hf := ih (fun q hq => hp q (List.mem_cons_of_mem _ hq)) (by omega)
    rw [prodOp,mul_apply_eq_comp,show B+(p.2*p.1^2+cost P)=B+cost P+p.2*p.1^2 by omega]
    exact hf.fejer (h p.1 hs (by omega)).1 (R p.1).contraction (R p.1).spatial hn hS hε (by omega)

theorem backward (P : List (ℕ × ℕ)) (hp : Valid P) (hu : B+cost P ≤ U)
    (hx : G.PacketApprox S M ε L B x) :
    G.PacketApprox S M ε L (B+cost P) (((prodOp (operator R) P)†) x) := by
  induction P generalizing B x with
  | nil =>
    have he : ContinuousLinearMap.adjoint (1 : G.form.H →L[ℂ] G.form.H) = 1 :=
      ContinuousLinearMap.adjoint_id
    simpa [prodOp,cost,he] using hx
  | cons p P ih =>
    obtain ⟨hs,hn⟩ := hp p List.mem_cons_self
    have he : cost (p::P) = p.2*p.1^2 + cost P := by simp [cost]
    rw [he] at hu ⊢
    have hl : p.1^2 ≤ p.2*p.1^2 := Nat.le_mul_of_pos_left _ hn
    have hf := hx.fejer (h p.1 hs (by omega)).2
      (by rw [ContinuousLinearMap.adjoint.norm_map]; exact (R p.1).contraction)
      (G.equilibrium.adjoint_commute (R p.1).spatial) hn hS hε (by omega)
    rw [prodOp,ContinuousLinearMap.mul_def,ContinuousLinearMap.adjoint_comp,
      ContinuousLinearMap.comp_apply,Rows.adjoint_fejer,← Nat.add_assoc]
    exact ih (fun q hq => hp q (List.mem_cons_of_mem _ hq)) (by omega) hf

theorem two_sided (P : List (ℕ × ℕ)) (hp : Valid P) (hu : 2*cost P ≤ U)
    {v : Loc d} (hv : Test 1 M v) (hvS : v ∈ S) (he : G.form.embed v = G.normalizedCurrent q) :
    G.PacketApprox S M ε L (2*cost P) (twoSided R P) := by
  have hx : G.PacketApprox S M ε L 0 (G.normalizedCurrent q) :=
    he ▸ PacketApprox.start hvS hv
  have hf := h.forward hS hε P hp (by omega) hx
  rw [zero_add] at hf
  rw [two_mul]
  exact h.backward hS hε P hp (by omega) hf

end StepBounds
end PhysicalCut
end Kpz.ThermalTransport.GibbsLimit
