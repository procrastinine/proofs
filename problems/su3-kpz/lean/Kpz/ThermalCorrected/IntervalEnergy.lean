import Kpz.ThermalCorrected.LocalTrial
import Kpz.ThermalCorrected.JoinCharge

/-!
# The interval Hamiltonian in a finite row

A bond at the right of an interval is added when its second site
arrives. A step confined to the last few sites therefore commutes
with every bond outside the enlarged step interval. This verifies
the two support conditions used for a long train.
-/

noncomputable section

open Matrix MeasureTheory Filter Finset Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Setting
open Kpz.Singlet Kpz.Rows Kpz.Yangian Kpz.ThermalState Kpz.ThermalTransport.Auxiliary
open scoped Topology InnerProductSpace ComplexConjugate Matrix.Norms.L2Operator

namespace Kpz.ThermalTransport.FiniteRow

variable {d n N r : ℕ} [NeZero d] {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]
    {η : Bond d} {B β t v C ρ : ℝ}

open Kpz.ThermalCurrent Kpz.Yangian.Corrected Kpz.Yangian.Corrected.Window Weighted

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {q : One d}
    {H J : M ι} {a m : ℕ} {ε : ℝ}

variable {l j e : ℕ}
    {P : Steps (Joint α d (n+1))}

/-- A missing bond at a free end contributes zero. -/
def incrementAt (η : Bond d) (α : Type) [Fintype α] [DecidableEq α] (n l j : ℕ) :
    Joint α d (n+1) :=
  if l < j ∧ j ≤ n then siteHom α _ (η.bondF 0 (n+1) ((j:ℤ)-1)) else 0

omit [Nonempty α] in
lemma interval_energy (η : Bond d) :
    energy (incrementAt η α n) 0 (n+1) = free η α n := by
  rw [energy,free,HZ_all,bondEnergy,map_sum,Nat.Ico_zero_eq_range,sum_range_succ',
    incrementAt,ite_eq_right (by omega),add_zero,Finset.sum_range]
  exact sum_congr rfl fun i _ => by
    simp [incrementAt,show (i:ℕ)+1≤n from i.isLt]

omit [Nonempty α] in
lemma interval_bound (η : Bond d) (l j : ℕ) :
    ‖energy (incrementAt η α n) l j‖ ≤ ((j-l:ℕ):ℝ)*‖η.h‖ := by
  unfold energy
  refine (norm_sum_le_of_le _ (n:=fun _ => ‖η.h‖) ?_).trans_eq (by simp)
  intro k _
  rw [incrementAt]
  split
  · exact (norm_siteHom _ _).trans (norm_bond _ _ _ _)
  · rw [norm_zero];exact norm_nonneg _

def IntervalLocal (P : Steps (Joint α d (n+1))) :=
  ∀ l k, l ≤ k → ∀ a : Fin (n+1), a.val < l ∨ k ≤ a.val → (SU α a).Comm (P l k : Joint α d (n+1))

omit [Nonempty α] [NeZero d] in
lemma IntervalLocal.step (hp : IntervalLocal P) (e : ℕ) (h : l ≤ j)
    (a : Fin (n+1)) (ha : a.val < max l (j-e) ∨ j < a.val) :
    (SU α a).Comm (Window.truncate P e l j : Joint α d (n+1)) := by
  rw [Window.truncate,Window.quotient,Submonoid.coe_mul]
  apply (SU α a).comm_mul
  · exact hp _ _ (by omega) _ (by omega)
  · exact adjoint_site (hp _ _ (by omega) _ (by omega))

omit [Nonempty α] in
lemma increment_comm {X : Joint α d (n+1)}
    (hx : ∀ i : Fin (n+1), i.val+1=j ∨ i.val=j → (SU α i).Comm X)
    (η : Bond d) (l : ℕ) : Commute X (incrementAt η α n l j) := by
  rw [incrementAt]
  split
  · rw [commutes_site_blocks]
    intro i k
    symm
    exact η.bondF_comm_of (by omega)
        (site_block (hx _ (by simp;omega)) i k)
        (site_block (hx _ (by simp;omega)) i k)
  · exact Commute.zero_right _

omit [Nonempty α] in
lemma IntervalLocal.shortRange (hp : IntervalLocal P) (he : 1 ≤ e) (η : Bond d) :
    ShortRange (Window.truncate P e) (incrementAt η α n) e where
  site := by
    intro l m j hl hj
    simp [incrementAt,show l < j by omega,show m < j by omega]
  early := by
    intro l m i j hi _ hj
    exact increment_comm (fun a ha => hp.step _ hi a (by omega)) _ _
  late := by
    intro l m i j _ hj hi
    exact increment_comm (fun a ha => hp.step _ hj a (by omega)) _ _

omit [Nonempty α] in
/-- The train identity on the sites before x. Only short tests wholly inside the physical sample are needed. -/
theorem interval_train_to {L x : ℕ} {X Y : ℕ → Joint α d (n+1)}
    (hp : IntervalLocal P) (hc : Consistent P e ε) (he : 1 ≤ e)
    (hε : 0 ≤ ε) (hB : 0 ≤ B) (hL : L ≤ 2*e) (hx : L ≤ x) (hn : x ≤ n+1)
    (hs : ∀ i j, j ≤ n+1 → i+L ≤ j → j ≤ i+2*e+1 →
      let H := energy (incrementAt η α n) i j
      ‖(P i j:Joint α d (n+1))*(H + X i) - (H + Y j)*P i j‖ ≤ ε ∧
      ‖X i‖ + ‖Y j‖ ≤ B) :
    let U := Window.row (Window.truncate P e) 0 x
    let H := energy (incrementAt η α n) 0 x
    ‖(U:Joint α d (n+1))*(H + X 0) - (H + Y x)*U‖ ≤
      (2*(x:ℝ)+1)*(1+(2*(e:ℝ)+1)*(2*((2*(e:ℝ)+1)*‖η.h‖)+B))*ε := by
  let K := 2*((2*(e:ℝ)+1)*‖η.h‖)+B
  have hk : 0 ≤ K := by unfold K;positivity
  have hf : ∀ i j, 0 ≤ i → j ≤ x → i+L ≤ j → j ≤ i+2*e+1 →
      let H := energy (incrementAt η α n) i j
      ‖(P i j:Joint α d (n+1))*(H + X i) - (H + Y j)*P i j‖ ≤ ε ∧
      ‖H + X i‖ + ‖H + Y j‖ ≤ K := by
    intro i j _ hj hl hu H
    obtain ⟨ht,hb⟩ := hs i j (hj.trans hn) hl hu
    have hH : ‖H‖ ≤ (2*(e:ℝ)+1)*‖η.h‖ := (interval_bound η i j).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast (show j-i ≤ 2*e+1 by omega))
        (norm_nonneg _))
    refine ⟨ht,(add_le_add (norm_add_le ..) (norm_add_le ..)).trans ?_⟩
    unfold K
    linarith
  have ht := hc.train_inside (C:=X) (E:=Y) hε hk hL (hp.shortRange he η)
    hf (by omega : 0+L ≤ x)
  simpa only [Window.train,Nat.sub_zero] using ht

omit [Nonempty α] in
/-- The train identity on the whole chain. -/
theorem interval_train {L : ℕ} {X Y : ℕ → Joint α d (n+1)}
    (hp : IntervalLocal P) (hc : Consistent P e ε) (he : 1 ≤ e)
    (hε : 0 ≤ ε) (hB : 0 ≤ B) (hL : L ≤ 2*e) (hn : L ≤ n+1)
    (hs : ∀ i j, j ≤ n+1 → i+L ≤ j → j ≤ i+2*e+1 →
      let H := energy (incrementAt η α n) i j
      ‖(P i j:Joint α d (n+1))*(H + X i) - (H + Y j)*P i j‖ ≤ ε ∧
      ‖X i‖ + ‖Y j‖ ≤ B) :
    let U := Window.row (Window.truncate P e) 0 (n+1)
    ‖(U:Joint α d (n+1))*(free η α n + X 0) - (free η α n + Y (n+1))*U‖ ≤
      (2*((n+1:ℕ):ℝ)+1)*(1+(2*(e:ℝ)+1)*(2*((2*(e:ℝ)+1)*‖η.h‖)+B))*ε := by
  rw [← interval_energy]
  exact interval_train_to hp hc he hε hB hL hn le_rfl hs

omit [Nonempty α] in
/-- The energy of the bonds before a site. -/
theorem interval_before (η : Bond d) (x : ℕ) :
    energy (incrementAt η α n) 0 x = siteHom α _ (bondEnergy η (univ.filter fun b : Fin n => b.val+1 < x)) := by
  rw [energy,Nat.Ico_zero_eq_range,bondEnergy,map_sum]
  simp only [incrementAt]
  rw [← sum_filter]
  symm
  refine sum_bij (fun b _ => b.val+1) (fun b hb => ?_) (fun b _ b' _ h => Fin.ext (Nat.succ_injective h)) (fun j hj => ?_) (fun b hb => ?_)
  · rw [mem_filter] at hb
    rw [mem_filter,mem_range]
    have := b.isLt
    omega
  · rw [mem_filter,mem_range] at hj
    refine ⟨⟨j-1,by omega⟩,?_,?_⟩
    · rw [mem_filter]
      exact ⟨mem_univ _,by change j-1+1 < x; omega⟩
    · change j-1+1 = j
      omega
  · push_cast
    rw [add_sub_cancel_right]

end Kpz.ThermalTransport.FiniteRow

