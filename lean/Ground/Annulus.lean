import Ground.Scale
import Kepler.Assembly

/-!
The fan and archive argument adapts the last part of
lispc/kepler-lean4, Kepler/Text/Capstone.lean (MIT, see LICENSE.kepler).
Here the starting point is an arbitrary packing in the annulus.
-/
open Classical
open Kepler.Geom Kepler.Text Kepler.Text.Fan Kepler.Graphs

namespace Kepler.Assembly

/-- The local bound before the reduction of the global density problem. -/
theorem scriptL_le_twelve (W : Set V3) (hp : Packing W) (hs : W ⊆ ballAnnulus) :
    scriptL W ≤ 12 := by
  apply le_of_not_gt
  intro excess
  obtain ⟨_,_,ineq,packing⟩ := nonlinearInequalities
  have main : lp_main_estimate := Kepler.Text.Local.JejtvgbDirect.lp_main_estimate_proved
  obtain ⟨V,hV⟩ := fcdjdot packing ⟨W,hp,hs,excess⟩
  have fan := contraveningFan V hV
  obtain ⟨L,good,H,hH,iso,y,hy,e⟩ :=
    Kepler.Graphs.StaticPeel.static_tame_classification_s7 V fan hV ineq main
  obtain ⟨K,hK,direct | mirror⟩ := elllnyz L y good (goodListArchive y hy) e H hH
  · exact linearProgrammingResultsTightS7 V fan
      ⟨ineq,main,y,hy,K,hK,hypermapIsoTrans iso direct⟩ hV
  · have negV := contraveningNegative V hV
    have negFan := contraveningFan _ negV
    have flip := hypermapOfFanNeg V hV fan negFan
    have opp := (isoOppositeEq _ _).mp iso
    exact linearProgrammingResultsTightS7 _ negFan
      ⟨ineq,main,y,hy,K,hK,hypermapIsoTrans (hypermapIsoTrans flip opp) mirror⟩ negV

end Kepler.Assembly

namespace Ground
open Kepler.Assembly

/-- The closed annulus inequality in contact-distance units. -/
theorem l12 : L12 := by
  apply l12_of_bound
  intro W hp sub
  have bound := scriptL_le_twelve W hp sub
  have hf := W.finite_toSet
  have eq : hf.toFinset = W := by ext; simp
  rwa [scriptL,dite_eq_left hf,eq] at bound

end Ground
