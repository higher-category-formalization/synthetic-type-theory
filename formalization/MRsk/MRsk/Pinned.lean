import MRsk.Replay
import Lean.Elab.Term

/-!
The three whole excerpts of sHoTT at f3176d9, including comments and LF.
Character literals keep reduction of UTF-8 decoding out of the kernel.
The live-file test checks their canonical UTF-8 encoding separately.
-/
namespace MRsk.Pinned

local macro "chars% " s:str : term => return Lean.quote s.getString.toList

def source : Source := ⟨
  chars% "#def Δ¹\n  : 2 → TOPE\n  := \\ t → TOP\n",
  chars% "#def hom\n  ( A : U)\n  ( x y : A)\n  : U\n  :=\n    ( t : Δ¹)\n  → A [ t ≡ 0₂ ↦ x , -- the left endpoint is exactly x\n        t ≡ 1₂ ↦ y]   -- the right endpoint is exactly y\n",
  chars% "#def id-hom\n  ( A : U)\n  ( x : A)\n  : hom A x x\n  := \\ t → x\n"⟩

def program : Program := ⟨1,0,0⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem generated : elaborate source = some program := by rfl

def artifact : Artifact := ⟨source, program⟩

theorem proposed : generate source.bytes = some artifact := by
  simp [generate, decode_bytes, generated, artifact]

theorem accepted : replay source.bytes artifact = true :=
  (replay_iff _ _).mpr ⟨rfl, generated, rfl⟩

def verified : Verified source.bytes artifact := replay_sound accepted

end MRsk.Pinned
