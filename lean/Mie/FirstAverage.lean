import Mie.PairAverage

noncomputable section
open scoped Classical
open Ground (E)
open Ground.Star Finset Real
namespace Mie
open Hcp Mie.Star
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def firstLabel : I → Index :=
  ![(false,1,0,0),(false,0,1,0),(false,-1,1,0),(false,-1,0,0),(false,0,-1,0),(false,1,-1,0),
    (true,0,0,0),(true,-1,0,0),(true,0,-1,0),(true,0,0,-1),(true,-1,0,-1),(true,0,-1,-1)]

lemma first_point (x : Shape) (j : I) : point x (firstLabel j) = step x j := by
  fin_cases j <;> simp [firstLabel,point,node,step] <;> abel

lemma first_lensq (A Q : ℝ) (j : I) :
    lensq A Q (firstLabel j) = if j < 6 then A else Q := by
  have t : ∀ j : I, hor (firstLabel j) = (if j < 6 then 9 else 3) ∧
      ver (firstLabel j) = if j < 6 then 0 else 6 := by decide +kernel
  rw [lensq,(t j).1,(t j).2]
  split <;> push_cast <;> ring

lemma sum_orbit (j : I) (g : I → ℝ) :
    (∑ l, g (ren l j)) = 2*∑ i : I, if (i < 6 ↔ j < 6) then g i else 0 := by
  have c : ∀ j i : I, (univ.filter fun l => ren l j = i).card =
      if (i < 6 ↔ j < 6) then 2 else 0 := by decide +kernel
  calc
    _ = ∑ l, ∑ i : I, if ren l j = i then g i else 0 := by simp
    _ = _ := by
      rw [sum_comm,mul_sum]
      apply sum_congr rfl
      intro i _
      rw [← sum_filter,sum_const,nsmul_eq_mul,c]
      split <;> norm_num

lemma orbital_mean {p : E} {F : Finset E} (g : Hex F p) (A Q : ℝ) (j : I) :
    (∑ l, (dist p (g.v (ren l j))^2 -
      lensq (A+strainA A F p) (Q+strainQ Q F p) (firstLabel j))) = 0 := by
  let z := fun i => dist p (g.v i)^2
  let u := fun i : I => if i < 6 then z i else 0
  let v := fun i : I => if i < 6 then 0 else z i
  have a : 6*(A+strainA A F p) = ∑ i, u i := by
    rw [strainA,g.sum_radial]
    simp only [g.flat]
    have e (i : I) : (if i < 6 then dist p (g.v i)^2-A else 0) = u i-(if i < 6 then A else 0) := by
      unfold u z; split <;> ring
    simp only [e,sum_sub_distrib,← sum_filter,sum_const,nsmul_eq_mul,
      show (univ.filter (fun i : I => i < 6)).card = 6 by decide +kernel]
    push_cast; ring
  have b : 6*(Q+strainQ Q F p) = ∑ i, v i := by
    rw [strainQ,g.sum_radial]
    simp only [g.flat]
    have e (i : I) : (if i < 6 then 0 else dist p (g.v i)^2-Q) = v i-(if ¬i < 6 then Q else 0) := by
      unfold v z; split_ifs <;> ring
    simp only [e,sum_sub_distrib,← sum_filter,sum_const,nsmul_eq_mul,
      show (univ.filter (fun i : I => ¬i < 6)).card = 6 by decide +kernel]
    push_cast; ring
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,first_lensq,card_univ,Fintype.card_fin]
  push_cast
  rw [sum_orbit j z]
  split
  · next e => simp only [e,iff_true]; unfold u at a; linarith only [a]
  · next e => simp only [e,iff_false,ite_not]; unfold v at b; linarith only [b]

namespace Frames
variable {n A Q t : ℝ} {F : Finset E} (f : Frames n A Q F)

lemma first_zero (ha : Apart 0.99 F) (ht : 1 ≤ t) (j : I) :
    f.moment t (firstLabel j) = 0 := by
  rw [moment,averaged,origin_rel,flags,sum_product,sum_comm]
  apply sum_eq_zero
  intro p hp
  obtain ⟨hp,hd⟩ := mem_filter.mp hp
  obtain ⟨g,hg⟩ := f.valid p hp (hd.clear ht)
  apply Eq.trans _ (orbital_mean g A Q j)
  apply sum_congr rfl
  intro l _
  have e : f.loc l p (firstLabel j) = g.v (ren l j) := by
    apply locate_eq ha (g.radial _).1
    rw [first_point]
    exact (hg l j).trans ((hd.star ht).trans ((hd.precise ht).trans (by norm_num)))
  simp only [place,f.loc_self hp ha,e]

end Frames
end Mie
