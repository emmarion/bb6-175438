(* lin3ya2_wstate, by hand (stage lin3ya2): THE ROW WALK BY STATES, the width an argument, NO CAP ON THE LEVEL.  The tests are lin3ya8's (lin3xu0 over the base), here only under the names used by lin3ya2_wfast and its users: one constant, not two.
   rows_sound: lin3ya8_z_xu0_state.rows_sound without the empty hypothesis on k. *)
From L3 Require lin3f27_link lin3e83_law lin3xu0_state lin3xu0_kind lin3xu0_row lin3xe2_num lin3ya0_width lin3ya0_z_w48_fast lin3ya8_z_xt0_num lin3ya8_z_xt0_tall lin3ya8_z_xu0_state lin3ya8_z_xu0_kind.
From Coq Require Import Arith List ZArith.
Notation tallE := lin3ya8_z_xt0_num.tallE.
Notation tallT := lin3ya8_z_xt0_num.tallT.
Notation carryT := lin3ya8_z_xu0_state.carryT.
Notation oddW := lin3ya8_z_xu0_state.oddW.
Notation testS := lin3ya8_z_xu0_state.testS.
Notation raiseT := lin3ya8_z_xu0_state.raiseT.
Notation rowS := lin3ya8_z_xu0_state.rowS.
Notation rowsS := lin3ya8_z_xu0_state.rowsS.
Notation row_sound := lin3ya8_z_xu0_state.row_sound.
Notation rowK := lin3ya8_z_xu0_kind.rowK.
Notation rowsK := lin3ya8_z_xu0_kind.rowsK.
Notation row_state := lin3ya8_z_xu0_kind.row_state.
Notation rowsK_states := lin3ya8_z_xu0_kind.rowsK_states.
Section WidthS.
Context {wdt:lin3ya0_width.Width}.
Local Open Scope nat_scope.
Definition rows_sound k X tb (K:7<=k) := lin3ya8_z_xu0_state.rows_sound k X tb K (Z.le_refl _).
End WidthS.
