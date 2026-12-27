import Ground.Polar
noncomputable section
open scoped RealInnerProductSpace Classical
open Finset
namespace Ground.Star
set_option linter.all false
set_option maxHeartbeats 1200000
variable {V : Finset E} {p : E} {x y : E → ℝ}

lemma Polar.around (s : Polar V p x y) (g : Gap V) {n : ℕ} (c : n ≤ (links V p).card) :
    ∃ v : Fin n → E, (∀ i, v i ∈ links V p) ∧ StrictMono (fun i => y (v i)) ∧
     ∀ i j, i < j → Sector (y (v j)-y (v i)) ∧ Sector (36000-(y (v j)-y (v i))) := by
  obtain ⟨z,m,w⟩ := s.sorted g c
  choose v a b using w
  have t : StrictMono (fun i => y (v i)) := by simpa only [b] using
    (show StrictMono (fun i => z i) from m)
  refine ⟨v,a,t,fun i j ij => s.gap_pair g (a _) (a _) ?_ (t ij).le⟩
  exact fun h => (t ij).ne (congrArg y h)

theorem degree_le (un : Unit V) (g : Gap V) (hp : p ∈ V) : (links V p).card ≤ 4 := by
  by_contra! h
  obtain ⟨x,y,s⟩ := polarize un hp
  obtain ⟨v,_,_,m⟩ := s.around g (n := 5) h
  have a := (m 0 1 (by decide)).1
  have b := (m 1 2 (by decide)).1
  have c := (m 2 3 (by decide)).1
  have d := (m 3 4 (by decide)).1
  have e := (m 0 4 (by decide)).2
  have f {i} (t : Sector i) (l : i ≤ 8000) : i ≤ 7052.88 := by
    rcases t with t|t
    · exact t.2
    · linarith
  have ha := a.min
  have hb := b.min
  have hc := c.min
  have hd := d.min
  have he := e.min
  linarith [f a (by linarith),f b (by linarith),f c (by linarith),f d (by linarith),
    f e (by linarith)]

structure Quad (V : Finset E) (p : E) (x y : E → ℝ) (a b c d : E) : Prop where
  polar : Polar V p x y
  eq : links V p = {a,b,c,d}
  ord : y a < y b ∧ y b < y c ∧ y c < y d
  one : Sector (y b-y a)
  two : Sector (y c-y b)
  three : Sector (y d-y c)
  four : Sector (36000-(y d-y a))

theorem quad (un : Unit V) (g : Gap V) (c : V.card = 12) :
    ∃ p ∈ V, ∃ x y a b c d, Quad V p x y a b c d := by
  obtain ⟨p,hp,h⟩ := highDegree V un c g
  obtain ⟨x,y,s⟩ := polarize un hp
  obtain ⟨v,l,k,m⟩ := s.around g h
  have e : Function.Injective v := fun i j e => k.injective (congrArg y e)
  have eq : (univ.image v) = links V p := by
    refine eq_of_subset_of_card_le (image_subset_iff.mpr fun i _ => l i) ?_
    rw [card_image_of_injective _ e,card_univ,Fintype.card_fin]
    exact degree_le un g hp
  rw [show (univ : Finset (Fin 4)) = {0,1,2,3} by decide] at eq
  simp only [image_insert,image_singleton] at eq
  exact ⟨p,hp,x,y,v 0,v 1,v 2,v 3,s,eq.symm,
    ⟨k (by decide : (0:Fin 4)<1),k (by decide : (1:Fin 4)<2),k (by decide : (2:Fin 4)<3)⟩,
    (m 0 1 (by decide)).1,(m 1 2 (by decide)).1,(m 2 3 (by decide)).1,(m 0 3 (by decide)).2⟩

def modTurn (t : ℝ) := if t < 0 then t + 36000 else t
def turn (y : E → ℝ) (b : E) (rev : Bool) (v : E) :=
  modTurn (if rev then y b-y v else y v-y b)

lemma c_mod (x y : ℝ) : C (modTurn x - modTurn y) = C (x-y) := by
  unfold modTurn
  split <;> split
  · congr 1; ring
  · rw [show x+36000-y=x-y+36000 by ring,c_shift]
  · rw [show x-(y+36000)=x-y-36000 by ring,c_shift']
  · rfl

lemma Polar.turn (s : Polar V p x y) {b : E} (hb : b ∈ V) (r : Bool) :
    Polar V p x (Star.turn y b r) := by
  have g (v) (hv : v ∈ V) : 0 ≤ Star.turn y b r v ∧ Star.turn y b r v < 36000 := by
    have a := s.west _ hb
    have c := s.east _ hb
    have d := s.west _ hv
    have e := s.east _ hv
    unfold Star.turn modTurn
    split <;> split <;> constructor <;> linarith
  refine ⟨s.low,s.top,fun v hv => (g v hv).1,fun v hv => (g v hv).2,s.level,?_⟩
  intro v hv w hw
  rw [s.dot v hv w hw,sph,sph,Star.turn,Star.turn,c_mod]
  cases r <;> simp
  left; rw [show y w-y v = -(y v-y w) by ring,c_neg]

def Cycle (V : Finset E) (p : E) (x : E → ℝ) (i j k l : ℝ) :=
  ∃ y a b c d, Quad V p x y a b c d ∧ y a = 0 ∧ y b = i ∧ y c = i+j ∧
    y d = i+j+k ∧ i+j+k+l=36000

variable {a b c d : E} {i j k l : ℝ}

lemma Quad.init (q : Quad V p x y a b c d) :
    Cycle V p x (y b-y a) (y c-y b) (y d-y c) (36000-(y d-y a)) := by
  have h : a ∈ V := (mem_filter.mp (show a ∈ links V p by simp [q.eq])).1
  have qa := q.ord
  obtain ⟨h1,h2,h3⟩ := qa
  have e0 : turn y a false a = 0 := by simp [turn,modTurn]
  have e1 : turn y a false b = y b-y a := if_neg (by linarith : ¬ y b-y a < 0)
  have e2 : turn y a false c = y c-y a := if_neg (by linarith : ¬ y c-y a < 0)
  have e3 : turn y a false d = y d-y a := if_neg (by linarith : ¬ y d-y a < 0)
  refine ⟨turn y a false,a,b,c,d,⟨q.polar.turn h _,q.eq,?_,?_,?_,?_,?_⟩,e0,e1,by linarith,
    by linarith,by ring⟩
  · rw [e0,e1,e2,e3]; exact ⟨by linarith,by linarith,by linarith⟩
  · rw [e1,e0,sub_zero]; exact q.one
  · rw [e2,e1,sub_sub_sub_cancel_right]; exact q.two
  · rw [e3,e2,sub_sub_sub_cancel_right]; exact q.three
  · rw [e3,e0,sub_zero]; exact q.four

lemma Cycle.rotate (z : Cycle V p x i j k l) : Cycle V p x j k l i := by
  obtain ⟨y,a,b,c,d,q,h0,h1,h2,h3,h4⟩ := z
  obtain ⟨u,v,w⟩ := q.ord
  have hb : b ∈ V := (mem_filter.mp (show b ∈ links V p by simp [q.eq])).1
  have e0 : turn y b false b = 0 := by simp [turn,modTurn]
  have e1 : turn y b false c = y c-y b := if_neg (by linarith : ¬ y c-y b < 0)
  have e2 : turn y b false d = y d-y b := if_neg (by linarith : ¬ y d-y b < 0)
  have e3 : turn y b false a = y a-y b+36000 := if_pos (by linarith : y a-y b < 0)
  have f := q.four.min
  refine ⟨turn y b false,b,c,d,a,⟨q.polar.turn hb _,?_,?_,?_,?_,?_,?_⟩,e0,by linarith,
    by linarith,by linarith,by linarith⟩
  · rw [q.eq]; ext; simp only [mem_insert,mem_singleton,or_comm,or_left_comm,or_assoc]
  · exact ⟨by linarith,by linarith,by linarith⟩
  · rw [e1,e0,sub_zero]; exact q.two
  · rw [e2,e1,sub_sub_sub_cancel_right]; exact q.three
  · rw [show turn y b false a - turn y b false d = 36000-(y d-y a) by linarith]; exact q.four
  · rw [show 36000-(turn y b false a - turn y b false b) = y b-y a by linarith]; exact q.one

lemma Cycle.mirror (z : Cycle V p x i j k l) : Cycle V p x l k j i := by
  obtain ⟨y,a,b,c,d,q,h0,h1,h2,h3,h4⟩ := z
  obtain ⟨u,v,w⟩ := q.ord
  have ha : a ∈ V := (mem_filter.mp (show a ∈ links V p by simp [q.eq])).1
  have e0 : turn y a true a = 0 := by simp [turn,modTurn]
  have e1 : turn y a true d = y a-y d+36000 := if_pos (by linarith : y a-y d < 0)
  have e2 : turn y a true c = y a-y c+36000 := if_pos (by linarith : y a-y c < 0)
  have e3 : turn y a true b = y a-y b+36000 := if_pos (by linarith : y a-y b < 0)
  have f := q.four.min
  refine ⟨turn y a true,a,d,c,b,⟨q.polar.turn ha _,?_,?_,?_,?_,?_,?_⟩,e0,by linarith,
    by linarith,by linarith,by linarith⟩
  · rw [q.eq]; ext; simp only [mem_insert,mem_singleton,or_comm,or_left_comm,or_assoc]
  · exact ⟨by linarith,by linarith,by linarith⟩
  · rw [show turn y a true d - turn y a true a = 36000-(y d-y a) by linarith]; exact q.four
  · rw [show turn y a true c - turn y a true d = y d-y c by linarith]; exact q.three
  · rw [show turn y a true b - turn y a true c = y c-y b by linarith]; exact q.two
  · rw [show 36000-(turn y a true b - turn y a true a) = y b-y a by linarith]; exact q.one
end Ground.Star
