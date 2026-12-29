module

public import TriangleGame.Row.CertSound
public import TriangleGame.Row.CertCover
public import TriangleGame.Row.CertData1
public import TriangleGame.Row.CertData2
public import TriangleGame.Row.CertData3
public import TriangleGame.Row.CertData4
public import TriangleGame.Row.CertData5

/-!
# The inequality for one kind

The three theorems on the table of `Kind.lean`: `kindBound_table` (here), `cond_table` (`CertCoverCheck.lean`) and
`cover` (`CertCover.lean`).
-/

@[expose] public section

namespace TriangleGame.Row

open Cert

/-- The computer-assisted inequality for one kind
(part (a) of Proposition `A:cert`). The 1,640 boxes of the certificate are checked by the kernel of Lean. -/
theorem kindBound_table : ∀ L ∈ table, KindBound L := by
  intro L hL
  obtain ⟨ha, hb⟩ := cond_table L hL
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hL
  have hi' : i < 19 := hi
  interval_cases i
  exacts [kindBound_of_lineOk ha hb line1, kindBound_of_lineOk ha hb line2, kindBound_of_lineOk ha hb line3,
    kindBound_of_lineOk ha hb line4, kindBound_of_lineOk ha hb line5, kindBound_of_lineOk ha hb line6,
    kindBound_of_lineOk ha hb line7, kindBound_of_lineOk ha hb line8, kindBound_of_lineOk ha hb line9,
    kindBound_of_lineOk ha hb line10, kindBound_of_lineOk ha hb line11, kindBound_of_lineOk ha hb line12,
    kindBound_of_lineOk ha hb line13, kindBound_of_lineOk ha hb line14, kindBound_of_lineOk ha hb line15,
    kindBound_of_lineOk ha hb line16, kindBound_of_lineOk ha hb line17, kindBound_of_lineOk ha hb line18,
    kindBound_of_lineOk ha hb line19]

end TriangleGame.Row
