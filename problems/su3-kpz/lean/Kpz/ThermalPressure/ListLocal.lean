import Kpz.ThermalPressure.CutList
import Kpz.ThermalDefect.CutRegister
import Kpz.ThermalTransport.UniformSteps

/-!
# Local approximations of the vector of a list of rows

The register of a row is forgotten after a buffer of fresh sites, so the
vector transported by the row is close to a local observable, whose
support is the length of the buffer. A second row moves this observable
and enlarges its support by one more buffer. The vector of a list is a
sum over its rows, and each term is localized in this way. Its support
is at most the sum of the squared lengths of the rows, up to one common
factor.
-/

noncomputable section

open Matrix Filter Kpz.Lax Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.ThermalState
open Kpz.ThermalCurrent
open scoped Matrix.Norms.L2Operator Topology InnerProduct

namespace Kpz.ThermalTransport.GibbsLimit

open Auxiliary

variable {d : ℕ} [NeZero d] {η : Bond d} {β : ℝ} {G : GibbsLimit η β}
  {M M' ε ε' : ℝ} {L U B n s b : ℕ} {x y : G.form.H}

namespace PacketApprox

theorem add (h : G.PacketApprox Set.univ M ε L B x) (h' : G.PacketApprox Set.univ M' ε' L B y) :
    G.PacketApprox Set.univ (M+M') (ε+ε') L B (x+y) := by
  obtain ⟨v,_,hv,he⟩ := h
  obtain ⟨w,_,hw,he'⟩ := h'
  refine ⟨v+w,Set.mem_univ _,hv.add hw,fun p W => ?_⟩
  rw [map_add,add_sub_add_comm,map_add,mul_add]
  exact (norm_add_le _ _).trans (add_le_add (he p W) (he' p W))

theorem zero : G.PacketApprox Set.univ 0 0 L B 0 :=
  ⟨0,Set.mem_univ _,Test.zero _ le_rfl,fun p W => by simp⟩

/-- A packet of length one is the vector itself. -/
theorem close (h : G.PacketApprox Set.univ M ε L B x) :
    ∃ v : Loc d, Test (1+B*L) M v ∧ ‖x - G.form.embed v‖ ≤ B*ε := by
  obtain ⟨v,_,hv,he⟩ := h
  refine ⟨v,hv,?_⟩
  have h₁ := he 0 1
  rwa [show G.equilibrium.packet 0 1 (x - G.form.embed v) = x - G.form.embed v by
    simp [Equilibrium.packet_apply,Equilibrium.wave,ph_zero,G.equilibrium.zero]] at h₁

end PacketApprox

section Register
variable {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] {R : Gate α d}

theorem finiteRegister_test (R : Gate α d) (Q : Matrix α α ℂ) (n : ℕ) :
    Test n ‖Q‖ (finiteRegister R Q n) := by
  refine ⟨HL_mono (Iv_subset (by omega) (by push_cast; omega)) (emb_mem _ _),?_⟩
  have he : padL d (-(n:ℤ)) (2*n+1) 0 (n+1) (R.Tb Q 1) = boxMatrix n (finiteRegister R Q n) := by
    rw [padL_apply,Nat.cast_zero,add_zero]
    rfl
  have h₁ : R.Tb (r := n+1) Q 1 = ptrA (registerSweep R Q (n+1)) := by
    rw [Gate.Tb,map_one,Matrix.mul_one,registerSweep]
  rw [← he,h₁]
  exact (Experiment.norm_padL_le (by omega) _ _).trans
    ((norm_ptrA _).trans (norm_registerSweep R Q _))

/-- The limit of the registers of a row is close to one of them, with a support that is the
length of the buffer. -/
theorem register_approx {Q : Matrix α α ℂ} (hs : Summable (weightedStep η β R))
    (hx : Tendsto (fun n => G.form.embed (finiteRegister R Q n)) atTop (𝓝 x))
    (hQ : ‖Q‖ ≤ M) (hb : b+1 ≤ s^2*L)
    (he : G.packetFactor 2 * M * registerTail η β R b ≤ (s^2:ℕ)*ε) :
    G.PacketApprox Set.univ M ε L (s^2) x := by
  have h₁ := finiteRegister_test R Q (b+1)
  refine ⟨finiteRegister R Q (b+1),Set.mem_univ _,
    ⟨(h₁.grow (by omega)).support,(h₁.grow (by omega)).bound.trans hQ⟩,fun p W => ?_⟩
  have h₂ := G.projection_packet (r := 0) (A := chargeSeed R Q) hs
    (by simpa only [projection_register] using hx) b p W
  rw [projection_register] at h₂
  refine h₂.trans (le_trans ?_ he)
  have h₃ : ‖chargeSeed R Q‖ ≤ M := (norm_registerSweep R Q 1).trans hQ
  have h₄ := registerTail_nonneg η β R b
  have h₅ := (zero_le_one).trans (G.packetFactor_ge 2)
  gcongr

/-- **A row at one scale.** Both the row and its transported charge are localized with a buffer
given by the decay of the register. -/
theorem row_approx {q : Yangian.One d} {Q : Matrix α α ℂ} {C : G.PhysicalCut q} {K : ℝ} {P : ℕ}
    (hp : 0 < G.susceptibility q) (hC : Realizes R Q C)
    (hd : BufferDecay K P s (weightedStep η β R)) (hK : 0 < K) (hs : 1 ≤ s) (hU : s^2 ≤ U)
    (hc : bufferConstant K P ≤ U) (hQ : ‖Q‖ ≤ M) (n W : ℕ) :
    G.LocalStep Set.univ M (G.packetFactor (1+W*bufferLength K P n U+2)*M*((U:ℝ)^n)⁻¹)
        (bufferLength K P n U) W (s^2) C.T ∧
      G.PacketApprox Set.univ M (G.packetFactor (1+W*bufferLength K P n U+2)*M*((U:ℝ)^n)⁻¹)
        (bufferLength K P n U) (s^2) C.transported := by
  obtain ⟨L,hL⟩ : ∃ L, L = bufferLength K P n U := ⟨_,rfl⟩
  have hM : 0 ≤ M := (norm_nonneg _).trans hQ
  have hU₁ : 1 ≤ U := (Nat.one_le_pow _ _ hs).trans hU
  have hL₀ : 0 < L := by rw [hL]; exact bufferLength_pos hK _ _ hU₁
  obtain ⟨b,hb⟩ : ∃ b, b+1 = s^2*L :=
    ⟨s^2*L-1,Nat.sub_add_cancel (show 0 < s^2*L by positivity)⟩
  have hsum := hd.summable hK hs (weightedStep_nonneg _ _ _)
  have ht : registerTail η β R b ≤ ((U:ℝ)^n)⁻¹ := hd.tail hsum hK hs hU hc (by rw [← hL]; exact hb.ge)
  have ht₀ := registerTail_nonneg η β R b
  rw [← hL]
  obtain ⟨F,hF⟩ : ∃ F, F = G.packetFactor (1+W*L+2) := ⟨_,rfl⟩
  have hF₀ : 0 ≤ F := by rw [hF]; exact zero_le_one.trans (G.packetFactor_ge _)
  have h₁ : F*M*registerTail η β R b ≤ (s^2:ℕ)*(F*M*((U:ℝ)^n)⁻¹) := by
    refine (mul_le_mul_of_nonneg_left ht (by positivity)).trans ?_
    exact le_mul_of_one_le_left (by positivity) (by exact_mod_cast Nat.one_le_pow _ _ hs)
  rw [← hF]
  constructor
  · exact (GibbsLimit.PhysicalCut.row _ hC.action).forward_step hsum hb.le (by rw [← hF]; exact h₁)
      (fun _ _ _ => Set.mem_univ _)
  · refine register_approx hsum (PhysicalCut.limit_transported hp hC) hQ hb.le (le_trans ?_ h₁)
    have h₂ : G.packetFactor 2 ≤ F := by rw [hF]; exact G.packetFactor_mono (by omega)
    gcongr

end Register

section Words
open Kpz.ThermalPressure.Kernel

variable {ι : Type} {V : ι → G.form.H →L[ℂ] G.form.H} {z : ι → G.form.H} {c : ι → ℕ}

theorem PacketApprox.word {l : List ι} (hV : ∀ i ∈ l, G.LocalStep Set.univ M ε L U (c i) (V i))
    (hn : ∀ i ∈ l, ‖V i‖ ≤ 1) (hm : ∀ i ∈ l, ∀ m y, G.form.T m (V i y) = V i (G.form.T m y))
    (hx : G.PacketApprox Set.univ M ε L B x) (hu : B+(l.map c).sum ≤ U) :
    G.PacketApprox Set.univ M ε L (B+(l.map c).sum) (wordMove V l x) := by
  induction l generalizing B x with
  | nil => simpa [wordMove] using hx
  | cons i l ih =>
    rw [List.map_cons,List.sum_cons] at hu ⊢
    have h₁ := hx.step (hV i List.mem_cons_self) (hn i List.mem_cons_self)
      (hm i List.mem_cons_self) (by omega)
    rw [← Nat.add_assoc]
    exact ih (fun j hj => hV j (List.mem_cons_of_mem _ hj))
      (fun j hj => hn j (List.mem_cons_of_mem _ hj))
      (fun j hj => hm j (List.mem_cons_of_mem _ hj)) h₁ (by omega)

/-- **The vector of a list is localized.** The support is proportional to the sum of the costs
of the rows. -/
theorem word_approx {l : List ι} (hM : 0 ≤ M) (hε : 0 ≤ ε)
    (hV : ∀ i ∈ l, G.LocalStep Set.univ M ε L U (c i) (V i))
    (hn : ∀ i ∈ l, ‖V i‖ ≤ 1) (hm : ∀ i ∈ l, ∀ m y, G.form.T m (V i y) = V i (G.form.T m y))
    (hz : ∀ i ∈ l, G.PacketApprox Set.univ M ε L (c i) (z i)) (hu : (l.map c).sum ≤ U) :
    G.PacketApprox Set.univ (l.length*M) (l.length*ε) L (l.map c).sum (wordSpin V z l) := by
  induction l with
  | nil => simpa [wordSpin] using PacketApprox.zero (G := G)
  | cons i l ih =>
    rw [List.map_cons,List.sum_cons] at hu ⊢
    have h₁ := PacketApprox.word (fun j hj => hV j (List.mem_cons_of_mem _ hj))
      (fun j hj => hn j (List.mem_cons_of_mem _ hj))
      (fun j hj => hm j (List.mem_cons_of_mem _ hj)) (hz i List.mem_cons_self) hu
    have h₂ := (ih (fun j hj => hV j (List.mem_cons_of_mem _ hj))
      (fun j hj => hn j (List.mem_cons_of_mem _ hj))
      (fun j hj => hm j (List.mem_cons_of_mem _ hj))
      (fun j hj => hz j (List.mem_cons_of_mem _ hj)) (by omega)).mono
        (mul_nonneg (Nat.cast_nonneg _) hε) (Nat.le_add_left (l.map c).sum (c i))
    have h₃ := h₁.add h₂
    rw [wordSpin,List.length_cons]
    push_cast
    rwa [add_mul,add_mul,one_mul,one_mul,add_comm (_*M),add_comm (_*ε)]

end Words
end Kpz.ThermalTransport.GibbsLimit
