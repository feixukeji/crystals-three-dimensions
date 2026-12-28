import Mie.Identify
noncomputable section
open scoped Classical
open Ground (E)
open Ground.Star Finset
namespace Mie
set_option maxHeartbeats 700000

/-- A square with opposite pairs i,j and u,v. -/
structure Square (i j u v : E) : Prop where
  ij : Diag i j
  uv : Diag u v
  iu : Edge i u
  iv : Edge i v
  ju : Edge j u
  jv : Edge j v

/-- All twelve bonds and three opposite pairs of an octahedron. -/
structure Octa (o k i j u v : E) : Prop where
  base : Square i j u v
  left : Square o k i j
  right : Square o k u v

variable {F : Finset E} {o i j k l u v : E}

namespace Star.Fan
lemma index (f : Fan F o) (hi : i ∈ F) (h : Edge o i) : ∃ a, f.v a = i :=
  f.get ((edge_first hi).mpr h)

lemma radial (f : Fan F o) (a : I) : f.v a ∈ F ∧ Edge o (f.v a) := by
  obtain ⟨⟨hne,hm⟩,hd⟩ := first_mem.mp (f.member a)
  exact ⟨hm,hne.symm,hd⟩

lemma base_square (f : Fan F o) (a b : I) (h : D f.h a b = 18) :
    ∃ i j, i ∈ first F o ∧ j ∈ first F o ∧ Square i j (f.v a) (f.v b) := by
  obtain ⟨c,d,cd,ac,ad,bc,bd⟩ := complement _ _ _ h
  exact ⟨_,_,f.member c,f.member d,f.diagonal cd,f.diagonal h,
    (f.bond.mpr ac).symm,(f.bond.mpr bc).symm,(f.bond.mpr ad).symm,(f.bond.mpr bd).symm⟩

/-- Viewed at i, the square continues through the common neighbour o. -/
lemma extend (f : Fan F i) (ho : o ∈ F) (hu : u ∈ F) (hv : v ∈ F)
    (io : Edge i o) (iu : Edge i u) (iv : Edge i v)
    (ou : Edge o u) (ov : Edge o v) (uv : Diag u v) :
    ∃ k ∈ F, Edge i k ∧ Diag o k ∧ Edge k u ∧ Edge k v := by
  obtain ⟨a,rfl⟩ := f.index ho io
  obtain ⟨b,rfl⟩ := f.index hu iu
  obtain ⟨c,rfl⟩ := f.index hv iv
  have bc := f.recognize (f.bond.mp ou) (f.bond.mp ov) uv
  obtain ⟨d,bd,cd,ad⟩ := through _ _ _ bc a (f.bond.mp ou.symm) (f.bond.mp ov.symm)
  exact ⟨_,(f.radial d).1,(f.radial d).2,f.diagonal ad,(f.bond.mpr bd).symm,
    (f.bond.mpr cd).symm⟩

lemma join (f : Fan F u) (ho : o ∈ F) (hi : i ∈ F) (hj : j ∈ F) (hk : k ∈ F) (hl : l ∈ F)
    (uo : Edge u o) (ui : Edge u i) (uj : Edge u j) (uk : Edge u k) (ul : Edge u l)
    (oi : Edge o i) (oj : Edge o j) (ik : Edge i k) (jl : Edge j l)
    (ij : Diag i j) (ok : Diag o k) (ol : Diag o l) :
    Edge k j ∨ Edge i l := by
  obtain ⟨a,rfl⟩ := f.index ho uo
  obtain ⟨b,rfl⟩ := f.index hi ui
  obtain ⟨c,rfl⟩ := f.index hj uj
  obtain ⟨d,rfl⟩ := f.index hk uk
  obtain ⟨e,rfl⟩ := f.index hl ul
  have bc := f.recognize (f.bond.mp oi) (f.bond.mp oj) ij
  have ad := f.recognize (f.bond.mp oi.symm) (f.bond.mp ik) ok
  have ae := f.recognize (f.bond.mp oj.symm) (f.bond.mp jl) ol
  exact (join_squares _ _ _ (f.bond.mp oi) _ (f.bond.mp oj) bc _ (f.bond.mp ik) ad _
    (f.bond.mp jl) ae).imp f.bond.mpr f.bond.mpr
end Star.Fan

open Mie.Star

/-- The finite join test replaces the five-point exclusion on a circle
in the position part of Lemma star. -/
theorem complete_square (ho : o ∈ F) (hi : i ∈ first F o) (hj : j ∈ first F o)
    (hu : u ∈ first F o) (hv : v ∈ first F o) (sq : Square i j u v)
    (fi : Fan F i) (fj : Fan F j) (fu : Fan F u) :
    ∃ k ∈ F, Octa o k i j u v := by
  have from_o {z : E} (h : z ∈ first F o) : z ∈ F ∧ Edge o z := by
    obtain ⟨⟨hn,hm⟩,hd⟩ := first_mem.mp h
    exact ⟨hm,hn.symm,hd⟩
  obtain ⟨mi,oi⟩ := from_o hi
  obtain ⟨mj,oj⟩ := from_o hj
  obtain ⟨mu,ou⟩ := from_o hu
  obtain ⟨mv,ov⟩ := from_o hv
  obtain ⟨k,mk,ik,ok,ku,kv⟩ := fi.extend ho mu mv oi.symm sq.iu sq.iv ou ov sq.uv
  obtain ⟨l,ml,jl,ol,lu,lv⟩ := fj.extend ho mu mv oj.symm sq.ju sq.jv ou ov sq.uv
  rcases fu.join ho mi mj mk ml ou.symm sq.iu.symm sq.ju.symm ku.symm lu.symm
      oi oj ik jl sq.ij ok ol with kj|il
  · exact ⟨k,mk,sq,⟨ok,sq.ij,oi,oj,ik.symm,kj⟩,ok,sq.uv,ou,ov,ku,kv⟩
  · exact ⟨l,ml,sq,⟨ol,sq.ij,oi,oj,il.symm,jl.symm⟩,ol,sq.uv,ou,ov,lu,lv⟩

theorem Deep.complete {m n : ℝ} (hd : Deep n F o 5) (H : Ground.L12) (s : Steep m n)
    (ho : o ∈ F) (hi : i ∈ first F o) (hj : j ∈ first F o)
    (hu : u ∈ first F o) (hv : v ∈ first F o) (sq : Square i j u v) :
    ∃ k ∈ F, Octa o k i j u v := by
  have fan {y} (h : y ∈ first F o) : Nonempty (Fan F y) :=
    (hd.restrict y (r := 3) (by linarith [(first_mem.mp h).2])).fan H s (first_mem.mp h).1.2
  exact complete_square ho hi hj hu hv sq (fan hi).some (fan hj).some (fan hu).some
end Mie
