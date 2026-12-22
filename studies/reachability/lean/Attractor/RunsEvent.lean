import Attractor.RunsView
open Finset Classical
noncomputable section
namespace Attractor.RC

variable {α : Type} {T U f g : ℤ → α} {u n m : ℕ} {a b c s t : ℤ} {d : Bool}
variable [Zero α] [LinearOrder α] [Fintype α]
variable {k j : ℕ} {p : ℤ} {x : Cell α}

abbrev Key := ℕ × ℕ

lemma med_eq {a' b' : ℤ} (h : Med T u a b f) (l : Med T u a' b' g)
    (e : pt d a b = pt d a' b') : a = a' ∧ b = b' ∧ f = g := by
  have := h.lo
  have := l.lo
  cases d <;> simp [pt] at e
  · apply runs_overlap h.run l.run a <;> omega
  · apply runs_overlap h.run l.run (b-2*u) <;> omega

def Wit.Y (w : Wit T u k x p) (d : Bool) : Key :=
  (rk (leaves T u) (label T u w.a w.b w.f (!d)) / k,qblock x)

def source (T : ℤ → α) (u k : ℕ) (d mode : Bool) (s : ℤ) (g : ℤ → α)
    (z : Lab α) (y : Key) :=
  y.1 = rk (leaves T u) (lab T u (!d) s g) / k ∧
  if mode then z = lab T u (!d) s g ∧ y.2 = 0
  else ∃ a b, Med T u a b g ∧ pt (!d) a b = s ∧ z = label T u a b g d ∧ y.2 = qval a b g / k

def Event (T : ℤ → α) (u k : ℕ) (d : Bool) (J : ℤ) (z : Lab α) (y : Key) :=
  ∃ s g, Edge T u (!d) s g ∧ J ≤ s ∧ s ≤ J+8192*u ∧
    ∃ mode, source T u k d mode s g z y

lemma source_unique {z z' : Lab α} {y y' : Key} {mode : Bool}
    (h : source T u k d mode s g z y) (l : source T u k d mode s g z' y') : z = z' ∧ y = y' := by
  obtain ⟨e,h⟩ := h
  obtain ⟨e',l⟩ := l
  have eq := e.trans e'.symm
  cases mode
  · obtain ⟨a,b,m,r,p,q⟩ := h
    obtain ⟨a',b',m',r',p',q'⟩ := l
    obtain ⟨rfl,rfl,_⟩ := med_eq m m' (r.trans r'.symm)
    exact ⟨p.trans p'.symm,Prod.ext eq (q.trans q'.symm)⟩
  · exact ⟨h.1.trans l.1.symm,Prod.ext eq (h.2.trans l.2.symm)⟩

def supported (T : ℤ → α) (u k : ℕ) (d : Bool) (s : ℤ) (g : ℤ → α)
    (z : Lab α × Key) := ∃ mode, source T u k d mode s g z.1 z.2

lemma events_few (J : ℤ) (F : Finset (Lab α × Key))
    (h : ∀ z ∈ F, Event T u k d J z.1 z.2) : F.card ≤ 16386 := by
  apply pack (T:=T) (d:= !d) (u:=u) F J 8192 2
    (fun z s g => supported T u k d s g z) h
  intro s g
  let R (m : Bool) (z : Lab α × Key) := source T u k d m s g z.1 z.2
  have one (m : Bool) : (F.filter (R m)).card ≤ 1 := by
    apply card_le_one.mpr
    intro z hz y hy
    exact Prod.ext (source_unique (mem_filter.mp hz).2 (mem_filter.mp hy).2).1
      (source_unique (mem_filter.mp hz).2 (mem_filter.mp hy).2).2
  refine (card_le_card (t := F.filter (R false) ∪ F.filter (R true)) ?_).trans
    ((card_union_le _ _).trans (Nat.add_le_add (one false) (one true)))
  intro z hz
  obtain ⟨l,m,r⟩ := mem_filter.mp hz
  cases m
  · exact mem_union_left _ (mem_filter.mpr ⟨l,r⟩)
  · exact mem_union_right _ (mem_filter.mpr ⟨l,r⟩)

lemma large_copy {J : ℤ} (h : V T d (128*u) p J) :
    ∃ t, let c := p+off d (128*u)
         J ≤ c+t ∧ c+t+128*u ≤ J+8192*u ∧ Copy T T c (c+128*u) t := by
  obtain ⟨z,l,r,e⟩ := h
  let c := p+off d (128*u)
  refine ⟨z-c,by unfold c; omega,by unfold c; omega,?_⟩
  intro x hx hy
  change c ≤ x at hx
  change x < c+128*u at hy
  have eq := e (x-c).toNat (by omega)
  change T (z+↑(x-c).toNat) = T (c+↑(x-c).toNat) at eq
  rwa [show z+↑(x-c).toNat = x+(z-c) by omega,show c+↑(x-c).toNat = x by omega] at eq

lemma big_window {J : ℤ} (w : Wit T u k x p) (h : w.good d)
    (v : V T d (128*u) p J) :
    ∃ z ∈ w.A d, Event T u k d J z.val (w.Y d) := by
  obtain ⟨t,l,r,e⟩ := large_copy v
  let s := pt (!d) w.a w.b
  have lo := w.low
  have hi := w.high
  have m := w.med.hi
  have h1 := h.1
  have range : J ≤ s+t ∧ s+t ≤ J+8192*u := by
    cases d <;> simp [s,pt,off] at h1 l r ⊢ <;> omega
  have cp : ∀ i, -(8*(u:ℤ)) ≤ i → i < 4*(u:ℤ) →
      T (loc (!d) s i+t) = T (loc (!d) s i) := by
    intro i li ri
    apply e <;> cases d <;> simp [off,s,pt,loc] at h1 ⊢ <;> omega
  have E : Edge T u (!d) (s+t) (sh w.f (-t)) := by
    apply (w.med.edge (!d)).move
    have := w.med.pat.pos
    have := w.med.pat.le
    exact fun i li ri => cp i (by omega) ri
  have eq : lab T u (!d) (s+t) (sh w.f (-t)) = label T u w.a w.b w.f (!d) :=
    lab_move (fun i l r => cp i l (by omega))
  have keyeq : (w.Y d).1 = rk (leaves T u) (lab T u (!d) (s+t) (sh w.f (-t))) / k :=
    by rw [eq]; rfl
  by_cases z : depth d w.a w.b p = 0
  · refine ⟨⟨_,w.med.leaf (!d)⟩,?_,_,_,E,range.1,range.2,true,keyeq,eq.symm,h.2 z⟩
    simp [Wit.A,z]
  · have cp' : Copy T T (w.a-1) (w.b+1) t := by
      intro i li ri
      apply e <;> cases d <;> simp [off,depth,idx,pt] at z ⊢ <;> omega
    have H := w.med.move cp'
    refine ⟨⟨_,H.leaf d⟩,?_,_,_,E,range.1,range.2,false,keyeq,
      w.a+t,w.b+t,H,by cases d <;> rfl,rfl,?_⟩
    · simp only [Wit.A,if_neg z,mem_node]
      apply moved_prefix
      intro i hi
      apply e <;> cases d <;> simp [depth,idx,pt,loc,off] at hi ⊢ <;> omega
    · simpa [Wit.Y,qval] using w.quo.symm

end Attractor.RC
