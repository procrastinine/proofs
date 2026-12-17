import Kpz.ThermalPressure.GreenTilt
import Kpz.ThermalState.FusionDistribution

/-!
# Linear Green relation for the fusion source
-/

noncomputable section

open Real Filter MeasureTheory Kpz.Profile Kpz.Profile.Cut Kpz.Profile.Scatter.Cell
open scoped Topology BigOperators

open Kpz.ThermalState.Fusion

namespace Kpz.ThermalPressure

variable {d n : ℕ} {i : RowIndex d} {z : ℂ}


/-- At a tilted gate the two neighbour sums receive F−G and G.
In the application to a thermal derivative G is the product of F
with the tilted probability. -/
def GreenRelation (F G : Family d) : Prop :=
  Remote fun i z => rim F i z = hor (F-G) i z + ver G i z

def greenDrift (P F : Family d) :=
  hor ((1-P)*F) + ver (P*F) - (2:ℂ) • F

variable {F G K X P : Family d}

lemma hor_add (F G : Family d) : hor (F+G) = hor F + hor G := by
  funext i z
  simp [hor,Finset.sum_add_distrib]

lemma hor_sub (F G : Family d) : hor (F-G) = hor F - hor G := by
  funext i z
  simp [hor,Finset.sum_sub_distrib]

lemma ver_add (F G : Family d) : ver (F+G) = ver F + ver G := by
  funext i z
  simp [ver,Finset.sum_add_distrib]

lemma ver_sub (F G : Family d) : ver (F-G) = ver F - ver G := by
  funext i z
  simp [ver,Finset.sum_sub_distrib]

lemma rim_hor (F : Family d) : rim (hor F) = hor (rim F) := by
  funext i z
  simp [rim,hor,Finset.sum_add_distrib]

lemma rim_ver (F : Family d) : rim (ver F) = ver (rim F) := by
  funext i z
  simp [rim,ver,Finset.sum_add_distrib]

lemma hor_ver (F : Family d) : hor (ver F) = ver (hor F) := by
  funext ⟨a,n⟩ z
  rw [hor_eq,ver_eq,ver_eq,ver_eq]
  simp only [hor_eq,Finset.sum_add_distrib]
  split <;> simp

lemma GreenRelation.add (h : GreenRelation F G) (g : GreenRelation K X) :
    GreenRelation (F+K) (G+X) := by
  refine (Remote.and h g).mono fun i z he => ?_
  rw [add_sub_add_comm,hor_add,ver_add,show rim (F+K) = rim F + rim K by
    funext i z;simp [rim];abel]
  simp only [Pi.add_apply,he.1,he.2]
  abel

lemma GreenRelation.smul (h : GreenRelation F G) (c : ℂ) :
    GreenRelation (c • F) (c • G) := by
  refine Remote.mono h fun i z he => ?_
  rw [← smul_sub, show rim (c • F) = c • rim F by funext i z;simp [rim,mul_add]]
  rw [Pi.smul_apply,Pi.smul_apply,he]
  simp only [smul_eq_mul,hor,ver,Pi.smul_apply,Finset.mul_sum,mul_add]

lemma GreenRelation.sum {ι : Type} (s : Finset ι) (f g : ι → Family d)
    (h : ∀ a ∈ s, GreenRelation (f a) (g a)) :
    GreenRelation (∑ a ∈ s, f a) (∑ a ∈ s, g a) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact Remote.all fun i z => by simp [rim,hor,ver]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha,Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self ..)).add (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

variable {site : RowIndex d} {atoms : AtomTable} {edge : ℕ → ℂ → ℂ}

lemma source_relation (hm : SourceModel site atoms edge) :
    GreenRelation (siteSource site atoms edge) (priorWeight * siteSource site atoms edge) := by
  apply Remote.all
  rintro ⟨a,n⟩ z
  have he := congrArg (read z) (congrFun (congrFun (hm.data.solves hm.fusion) n) a)
  have hz : read z (point d (site.1.val+1) (site.2+1) n a) = 0 := by
    rw [point];split <;> simp [read_origin]
  rw [equation_weighted,map_sub,map_sub,map_sub,read_Z,map_sum,hz] at he
  simp only [map_smul,smul_eq_mul,apply_ite (read z),map_zero,ThermalState.Fusion.weighted,sub_mul,one_mul] at he
  rw [rim,hor_eq,ver_eq]
  simp only [Pi.sub_apply,Pi.mul_apply,priorWeight,siteSource_eq,view]
  linear_combination he


end Kpz.ThermalPressure
