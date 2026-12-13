module

public import Quench.Three.Gibbs

/-!
# A uniform description of every bounded spectral window

The gap and momentum limits put a nearby pair of chiral indices on
each sufficiently large ring. Translation invariance makes the scaled
momentum exactly constant once its limit is within one quantum.
-/

@[expose] public section
noncomputable section

open Finset Matrix Filter Topology
namespace Quench.Potts.Three.Spectral

open Inversion Real

variable {ι : Type*} {l : Filter ι} {f : Ultrafilter ι} {N : ι → ℕ}
  {L : ∀ i, Level (N i)} {n : ℕ} {D ε x p : ℝ} {s : Prop}

def rateAt (a : ℝ) (m k : ℕ) := 2*π*(2*a+(m:ℝ)+k) - 2*π/15

def JointApprox (L : Level n) (ε : ℝ) :=
  ∃ a, Offset L.Neutral a ∧ ∃ m k : ℕ,
    |n*L.rate normalization - rateAt a m k| ≤ ε ∧
    n*L.momentum = 2*π*((m:ℝ)-k)

theorem fixed_momentum {m k : ℕ}
    (hp : Tendsto (fun i => (N i:ℝ)*(L i).momentum) l (𝓝 (2*π*((m:ℝ)-k)))) :
    ∀ᶠ i in l, (N i:ℝ)*(L i).momentum = 2*π*((m:ℝ)-k) := by
  have hv := hp.div_const (2*π)
  rw [mul_div_cancel_left₀ _ (by positivity)] at hv
  filter_upwards [hv.eventually (lt_mem_nhds (show (m:ℝ)-k-1 < m-k by linarith)),
    hv.eventually (gt_mem_nhds (show (m:ℝ)-k < m-k+1 by linarith))] with i hi hj
  obtain ⟨j,h⟩ := (L i).integer_momentum
  change (m:ℝ)-k-1 < (N i:ℝ)*(L i).momentum / (2*π) at hi
  change (N i:ℝ)*(L i).momentum / (2*π) < (m:ℝ)-k+1 at hj
  rw [h] at hi hj
  have hj₁ : (m:ℤ)-k-1 < j := by exact_mod_cast hi
  have hj₂ : j < (m:ℤ)-k+1 := by exact_mod_cast hj
  have hj₃ : (j:ℝ) = (m:ℝ)-k := by exact_mod_cast (show j = (m:ℤ)-k by omega)
  exact ((div_eq_iff (by positivity)).mp (h.trans hj₃)).trans (mul_comm _ _)

theorem fixed_sector (f : Ultrafilter ι) (P : ι → Prop) :
    ∃ s : Prop, ∀ᶠ i in f, P i ↔ s := by
  by_cases h : ∀ᶠ i in f, P i
  · exact ⟨True,h.mono fun _ hi => iff_true_intro hi⟩
  exact ⟨False,(not_eventually.mp h).eventually.mono fun _ hi => iff_false_intro hi⟩

theorem uniform_joint (D : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ L : Level n,
      n*L.rate normalization ≤ D → JointApprox L ε := by
  by_contra h
  have hb : ∃ᶠ n : ℕ in atTop, ∃ L : Level n,
      n*L.rate normalization ≤ D ∧ ¬JointApprox L ε := by
    refine (not_eventually.mp h).mono fun n hi => ?_
    push Not at hi
    exact hi
  let Ω := ringVacuum Colour
  obtain ⟨f,hf,L,hL⟩ := frequent_level (N := id) Ω hb
  have hn : Tendsto (@id ℕ) (f : Filter ℕ) atTop := tendsto_id.mono_left hf
  have hv := vacuum_limit.mono_left (show (f : Filter ℕ) ≤ atTop from hf)
  have hd : ∀ᶠ n : ℕ in (f : Filter ℕ), (n:ℝ)*(L n).gap (Ω n) ell ≤ D+1 := by
    filter_upwards [hL,hv.eventually (gt_mem_nhds (show 2*π/15 < 1 by
      linarith [pi_lt_four]))] with n hi hh
    rw [(L n).gap_eq (Ω n) normalization]
    unfold Ω
    linarith [hi.1]
  obtain ⟨s,hs⟩ := fixed_sector f (fun n => (L n).Neutral)
  obtain ⟨x,_,p,ht,hx,hp⟩ := bounded_tower (N := id) (L := L) Ω hn hd hs
  obtain ⟨a,ha,m,k,hm,hk⟩ := ht.integral
  rw [hk] at hp
  have hr : Tendsto (fun n : ℕ => (n:ℝ)*(L n).rate normalization) (f : Filter ℕ) (𝓝 (rateAt a m k)) := by
    rw [rateAt,← hm]
    refine (hx.sub hv).congr fun n => ?_
    rw [(L n).gap_eq (Ω n) normalization]
    simp only [id_eq,Ω]
    ring
  have hh := (hr.sub_const (rateAt a m k)).abs
  rw [sub_self,abs_zero] at hh
  obtain ⟨n,hi,hn',hs',hh'⟩ := (hL.and ((fixed_momentum (N := id) (L := L) hp).and
    (hs.and (hh.eventually (gt_mem_nhds hε))))).exists
  have ha' : Offset (L n).Neutral a := by rw [hs'];exact ha
  exact hi.2 ⟨a,ha',m,k,(le_of_lt hh'),hn'⟩

end Quench.Potts.Three.Spectral
end
