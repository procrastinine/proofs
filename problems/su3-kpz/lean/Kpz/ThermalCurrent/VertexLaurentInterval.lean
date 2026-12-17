import Kpz.ThermalCurrent.VertexLaurentSite

/-!
# Erasure for a sweep over a fixed number of sites

Different sites share the same auxiliary register. Their physical
generators commute, so the order-two calculation still applies
without a statistical independence assumption across the sites.
-/

noncomputable section
set_option linter.unusedSectionVars false

open Matrix Finset Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Profile
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.ThermalCurrent.Laurent

universe u

variable {I : Type u} {α β : I → Type}
    [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] [∀ i, Nonempty (α i)]
    [∀ i, Fintype (β i)] [∀ i, DecidableEq (β i)] [∀ i, Nonempty (β i)]
    {d N k l n m p : ℕ} {G : LieAlg N} {V : Rep G (Fin d)} {h : ℝ}

open Kpz.Lax Kpz.ThermalTransport.Auxiliary

open Kpz.ThermalRegister
open Quadratic

variable {τ ε : Scale I} {B : ∀ i, Series (α i) d} {M : Exchange α β}
    {t : I} {ι : Type} [Fintype ι] [DecidableEq ι]

open Kpz.ThermalState.Block

def generators (V : Rep G (Fin d)) (m : ℕ) : Fin N → Mat (Cfg d m) :=
  fun a => sumSpin (V.T a) m

namespace Source

variable (P : Source V β h) (τ : Scale I)

def slab (m : ℕ) : Table β (Cfg d m) :=
  table fun t => ((P.actual τ t).Ug (r:=m))ᴴ

lemma slab_unit (m : ℕ) : star (P.slab τ m) * P.slab τ m = 1 := by
  apply pack_ext
  intro t
  rw [map_mul,pack_star,slab,pack_table,conjTranspose_conjTranspose,map_one]
  exact (P.actual τ t).Ug_unitary.2

lemma slab_commute (m : ℕ) (a : Fin N) :
    Commute (P.slab τ m) (jointSpin P.spin (generators V m) a) := by
  apply pack_ext
  intro t
  rw [map_mul,map_mul,jointSpin,map_add,pack_fixed,pack_scalar,slab,pack_table]
  have he := congrArg Matrix.conjTranspose (sweep_commutes (R:=P.actual τ t)
    (Q:=P.spin a t) (q:=V.T a) ((P.gate t).rotate _ a) m).eq
  rw [conjTranspose_mul,conjTranspose_mul,conjTranspose_add,conjTranspose_auxHom,
    conjTranspose_siteHom,show (P.spin a t)ᴴ = P.spin a t from (P.gate t).hermT a] at he
  simp only [sumSpin,conjTranspose_sum,conjTranspose_loc,V.herm] at he
  exact he.symm

lemma slab_word (m : ℕ) : P.slab τ m =
    star (((lI m).map fun j => place j (P.gateTable τ)).prod) := by
  apply pack_ext
  intro t
  rw [slab,pack_table,pack_star,map_list_prod,List.map_map]
  rfl

variable [NeZero d]

lemma interval (hv : 0 < V.cT) (hh : 0 < h)
    (hu : Stable B M (freshTable α (P.gateTable τ))) (m : ℕ) :
    ∃ e, Sweep B M (P.noise τ hv hh) (generators V m) (P.slab τ m) e := by
  have hbase : Sweep B M (P.noise τ hv hh) (-V.T) (P.gateTable τ) (P.phase τ) :=
    ⟨P.leading τ hv hh, hu⟩
  have ha := hbase.adj (P.unit_left τ)
  rw [neg_neg] at ha
  have step (l : List (Fin m)) (hl : l.Nodup) :
      ∃ e, Sweep B M (P.noise τ hv hh) (fun a => ∑ i ∈ l.toFinset, loc i (V.T a))
        (star ((l.map fun j => place j (P.gateTable τ)).prod)) e := by
    induction l with
    | nil =>
      refine ⟨0,?_⟩
      simp
      exact Sweep.one
    | cons i l ih =>
      obtain ⟨hi,hl⟩ := List.nodup_cons.mp hl
      obtain ⟨e,he⟩ := ih hl
      have hdis (a : Fin N) :
          Commute (∑ j ∈ l.toFinset, loc j (V.T a)) (loc i (V.T a)) := by
        rw [commute_iff_eq,Finset.mul_sum,Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro j hj
        exact loc_comm (by rintro rfl; exact hi (List.mem_toFinset.mp hj)) _ _
      have hp := he.prod (ha.placed i) hdis
      rw [place_adj] at hp
      refine ⟨e + -P.phase τ,?_⟩
      rw [List.map_cons,List.prod_cons,star_mul]
      have hd : (fun a => ∑ j ∈ (i::l).toFinset, loc j (V.T a)) =
          (fun a => ∑ j ∈ l.toFinset, loc j (V.T a)) + (fun a => loc i (V.T a)) := by
        funext a
        rw [List.toFinset_cons,Finset.sum_insert (by simpa using hi),Pi.add_apply,add_comm]
      rw [hd]
      exact hp
  have ht : (lI m).toFinset = univ := by ext; simp [mem_lI]
  have hs := step (lI m) (lI_nodup m)
  rw [ht] at hs
  rw [P.slab_word τ m]
  exact hs

theorem erase (hv : 0 < V.cT) (hh : 0 < h) (hN : 0 < N)
    {T : Fin N → Family α} (hb : Moments B ε)
    (hp : Passage B M (P.noise τ hv hh) T V.T (P.gateTable τ) (P.phase τ))
    (hu : Stable B M (freshTable α (P.gateTable τ)))
    (hm : ∀ a, Commute M.U (left β (T a)+right α (P.spin a)))
    {χ : ℝ} (hχ : 0 < χ) (hcut : 0 < p) (m : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (t : I), C * τ.value t ≤ χ/(4*N)/4 →
      τ.value t * (generatorCost V h^2 * χ) ≤ 1 →
      (P.s t:ℝ)^2 ≤ 2*N*Response.variance (P.gate t) →
      ∀ X : Mat (Cfg d m), physicalLap (generators V m) X = (χ:ℂ) • X → ∀ n : ℕ,
      normalizedHS (pack t ((advance M (P.slab τ m) ^ n) (fixed α X))) ≤
        coeffCost X * ((C+8*C/(χ/(4*N)*τ.value t^2))^p *
          ((1-χ/(4*N)*τ.value t^2/2)^n + ε.value t^p)) := by
  obtain ⟨_,hr⟩ := P.interval τ hv hh hu m
  have hc := covariance_of_rotations T P.spin hp.herm P.spin_herm hr.lead.herm hm (P.slab_commute τ m)
  obtain ⟨C,hC,he⟩ := Laurent.erase hb hp hr hc (P.slab_unit τ m) χ hcut
    (by positivity : 0 < χ/(4*N))
  exact ⟨C,hC,fun t ht hs hvar => he t ht (P.gap τ hN hv hvar hχ hs)⟩

end Source
end Kpz.ThermalCurrent.Laurent
