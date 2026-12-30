import LICSModes.Admissibility

/-! Every typed equality certifies the formation of its type and the
typing of both endpoints. In particular β and η preserve typing. -/
namespace RSTT.LICS
open Mode
variable {n : Nat} {Γ : Ctx n}

def Regular (Γ : Ctx n) : Judg n → Prop
  | .ty _ => True
  | .tm _ A => Derives Γ (.ty A)
  | .teq A B => Derives Γ (.ty A) ∧ Derives Γ (.ty B)
  | .eq t u A => Derives Γ (.ty A) ∧ Derives Γ (.tm t A) ∧ Derives Γ (.tm u A)

set_option maxHeartbeats 1200000 in
theorem Derives.regular {j : Judg n} (d : Derives Γ j) (h : Valid Γ) : Regular Γ j := by
  induction d <;> simp only [Regular] at *
  case var h' => exact h.lookup _ plain h'
  case star => exact .one
  case lit => exact .bit
  case cond b _ _ x _ _ _ _ => exact b.instantiate x
  case pair a b _ _ _ _ _ _ => exact .sigma a b
  case fst _ ih =>
    cases ih h with
    | sigma a _ => exact a
  case snd p ih =>
    cases ih h with
    | sigma _ b => exact b.instantiate (.fst p)
  case refl a x _ _ => exact .path a x x
  case ind _ _ b _ y p _ _ _ _ _ _ => exact b.sub (.double y p)
  case lam a b _ _ _ _ => exact .pi a b
  case ap f x ih _ =>
    cases ih h with
    | pi a b => exact b.instantiate x
  case intro _ i => exact .box (i (h.lock _))
  case letMod _ b _ u _ _ _ _ => exact b.instantiate u
  case eqRefl x i => exact ⟨i h,x,x⟩
  case eqSymm i => exact ⟨(i h).1,(i h).2.2,(i h).2.1⟩
  case eqTrans i j => exact ⟨(i h).1,(i h).2.1,(j h).2.2⟩
  case tyRefl a _ => exact ⟨a,a⟩
  case tySymm i => exact ⟨(i h).2,(i h).1⟩
  case tyTrans i j => exact ⟨(i h).1,(j h).2⟩
  case conv _ j => exact (j h).2
  case eqConv _ p i j =>
    exact ⟨(j h).2,.conv (i h).2.1 p,.conv (i h).2.2 p⟩
  case tyCong _ b i _ =>
    obtain ⟨_,x,y⟩ := i (h.lock _)
    exact ⟨b.instantiate x,b.instantiate y⟩
  case congr e t i j =>
    obtain ⟨a,x,y⟩ := i (h.lock _)
    have b := j (h.snoc a)
    exact ⟨b.instantiate x,t.sub (.single x),
      .conv (t.sub (.single y)) (.tySymm (.tyCong e b))⟩
  case piCong _ _ d i j _ =>
    obtain ⟨a,c⟩ := i (h.lock _)
    exact ⟨.pi a (j (h.snoc a)).1,.pi c d⟩
  case sigmaCong _ _ d i j _ =>
    obtain ⟨a,c⟩ := i h
    exact ⟨.sigma a (j (h.snoc (μ := plain) a)).1,.sigma c d⟩
  case boxCong i => exact ⟨.box (i (h.lock _)).1,.box (i (h.lock _)).2⟩
  case lamCong a b _ _ _ i =>
    exact ⟨.pi a b,.lam a b (i (h.snoc a)).2.1,.lam a b (i (h.snoc a)).2.2⟩
  case beta a b t x _ _ _ _ =>
    exact ⟨b.instantiate x,.ap (.lam a b t) x,t.sub (.single x)⟩
  case eta a b f _ _ _ => exact ⟨.pi a b,.lam a b f.openPi,f⟩
  case letBeta a b v x _ _ _ _ =>
    have z := x
    rw [← Ctx.lock_lock] at z
    exact ⟨b.instantiate (.intro z),.letMod a b v (.intro z),v.applyBranch x⟩
  case indBeta a x b d _ _ _ _ =>
    exact ⟨b.sub (.double x (.refl a x)),.ind a x b d x (.refl a x),d⟩
  case fstBeta a b x y _ _ _ _ => exact ⟨a,.fst (.pair a b x y),x⟩
  case sndBeta a b x y _ _ _ _ =>
    exact ⟨b.instantiate x,.conv (.snd (.pair a b x y))
      (.tyCong (μ := plain) (.fstBeta a b x y) b),y⟩
  case pairEta z i =>
    have h' := i h
    cases h' with
    | sigma a b => exact ⟨.sigma a b,.pair a b (.fst z) (.snd z),z⟩
  case condTrue b x y _ _ _ => exact ⟨b.instantiate .lit,.cond b x y .lit,x⟩
  case condFalse b x y _ _ _ => exact ⟨b.instantiate .lit,.cond b x y .lit,y⟩
  case modPath a x y p _ _ _ _ => exact .box (.path a x y)
  case unmodPath a x y p _ _ _ _ => exact .path (.box a) (.intro x) (.intro y)
  case sect a x y p _ _ _ _ =>
    exact .path (.path (.box a) (.intro x) (.intro y)) (.unmodPath a x y (.modPath a x y p)) p
  case retr a x y p _ _ _ _ =>
    exact .path (.box (.path a x y)) (.modPath a x y (.unmodPath a x y p)) p
  case modBeta a x _ _ =>
    exact ⟨.box (.path a x x),.modPath a x x (.refl (.box a) (.intro x)),.intro (.refl a x)⟩

end RSTT.LICS
