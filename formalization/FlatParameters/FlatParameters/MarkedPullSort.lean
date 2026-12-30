import FlatParameters.MarkedPull

/-! The type of the pulled marking, derived from the open judgment
for its result. Insert the closed section-comparison argument last. -/
namespace RSTT.FlatParameters.Derivation.MarkedRows.Pull
open TT TT.Form
open GlueLift (mapType whole)
open RelativeGluing (arrow familyMap)
set_option maxRecDepth 36000
set_option maxHeartbeats 9600000

theorem openSort : Every s1.env (pullType 1) (.univ 1) :=
   (.pi (checkedOpen (σ:=s1) (x:=U 0 1) (y:=.univ 1) (by unfold validOpen; decide +kernel))
    (.pi (checkedOpen (σ:=s2) (x:=i 2) (y:=.univ 0) (by unfold validOpen; decide +kernel))
     (.pi (checkedOpen (σ:=s3) (x:=U 0 3) (y:=.univ 1) (by unfold validOpen; decide +kernel))
      (.pi (checkedOpen (σ:=s4) (x:=arr t i 4) (y:=.univ 0) (by unfold validOpen; decide +kernel))
       (.pi (checkedOpen (σ:=s5) (x:=arrow t 5) (y:=.univ 1) (by unfold validOpen; decide +kernel))
        (.pi (checkedOpen (σ:=s6) (x:=mapType i 6) (y:=.univ 1) (by unfold validOpen; decide +kernel))
         (.pi (checkedOpen (σ:=s7) (x:=predicate t 7) (y:=.univ 1) (by unfold validOpen; decide +kernel))
          (.pi (checkedOpen (σ:=s8) (x:=relabel i t u w m r 8) (y:=.univ 1) (by unfold validOpen; decide +kernel))
           (.pi (checkedOpen (σ:=s9) (x:=arrow i 9) (y:=.univ 1) (by unfold validOpen; decide +kernel))
            (.pi (checkedOpen (σ:=s10) (x:=arrow i 10) (y:=.univ 1) (by unfold validOpen; decide +kernel))
             (.pi (checkedOpen (σ:=s11) (x:=arrow i 11) (y:=.univ 1) (by unfold validOpen; decide +kernel))
              (.pi (checkedOpen (σ:=s12) (x:=familyMap i f g 12) (y:=.univ 0) (by unfold validOpen; decide +kernel))
               (.pi (checkedOpen (σ:=s13) (x:=whole i f g h q 13) (y:=.univ 0) (by unfold validOpen; decide +kernel))
                (.pi (checkedOpen (σ:=s14) (x:=onLine i b m f h q v 14) (y:=.univ 0) (by unfold validOpen; decide +kernel))
                 (.pi (checkedOpen (σ:=s15) (x:=app q b 15) (y:=.univ 0) (by unfold validOpen; decide +kernel))
                    goalReady)))))))))))))))
theorem pullSort : Every .empty (pullType 0) (.univ 1) := insert openSort slotChecked
end RSTT.FlatParameters.Derivation.MarkedRows.Pull
