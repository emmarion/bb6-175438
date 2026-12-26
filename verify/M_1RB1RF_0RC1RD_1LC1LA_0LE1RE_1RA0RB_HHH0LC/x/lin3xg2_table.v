(* lin3xg2_table: the number layer read off a LineLevel r: what an instance proves is one of table_tab (a kind per row) or dates_tab (cut / tied by the dates) *)
From Coq Require Import List Arith Lia ZArith.
Import ListNotations.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e221_loop lin3y01h_cap lin3ex6u_y01h_free lin3ex6u_base.
From L3 Require lin3ex6_open lin3h17_e546_gate lin3h05_origin lin3f27_link lin3x12_guard lin3x20_guard lin3xg2_free lin3x32_frame lin3v05_end lin3i22_rear lin3w48_c_y01g_num lin3w48_c_y01g_fast lin3w48_fast lin3ex6u_fast lin3xg2_kind lin3xg2_rows.
From L3 Require Import lin3xe5_num lin3xf2_free lin3xf2_num lin3xg2_num lin3xg2_level lin3xg2_root.
Local Open Scope bool_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Section Tab.
Variables (N:nat) (r:LineLevel).
Local Notation D := (datesZ (N-2) (lCut r)).
Local Notation hx := (idx (lU r)).
Local Notation qx := (quo (lU r)).
Local Notation X := (lin3w48_c_y01g_num.scaleZ (level N)).
Definition baseL : bool := baseRows (level N) (N-2) (indexC r) X (lM r) hx qx D (startZ r) (endZ r).
Definition threeL : bool := threeT N D.
Definition cutL (j:nat) : bool := cutT1 (level N) X (S j) (tz D j) (mz hx D j-1)%Z.
Definition kindL (j:nat) (f:lin3f27_link.front->lin3f27_link.front) : Prop := lin3xg2_kind.kindAt N (Z.to_nat hx) (indexC r) (HfOf D) (qfOf D) j f.
Variables m CR QE : nat.
Hypothesis K : 9<=level N<=level N.
Hypothesis V : Z.of_nat m=lM r.
Hypothesis Lf : lin3ex6_open.openReady (level N).
Hypothesis Lim : forall Q,Q<=4*m+11 -> @lin3h17_e546_gate.rootLimit true (level N) Q.
Hypothesis Room : forall Q,Q<=4*m+11 -> lin3h05_origin.roomAtO true N Q.
Hypothesis Cap : (Z.of_nat (level N)<=1072000000)%Z.
Hypothesis Late : CR<S QE.
Hypothesis EC : Z.of_nat CR=startZ r.
Hypothesis EQ : Z.of_nat QE=endZ r.
Hypothesis B : baseL=true.
Let KM : level N=N-2+6. Proof. clear - K. unfold level in *. lia. Qed.
Let K7 : 7<=level N. Proof. clear - K. lia. Qed.
Let Q0 := quo_range (lU r).
Definition three_tab : threeL=true -> lin3xg2_rows.rowThree N (HfOf D) (qfOf D) := three_num N (N-2) (indexC r) m _ hx qx D _ _ K7 V Q0 B K Lf Lim.
Hypothesis R3 : lin3xg2_rows.rowThree N (HfOf D) (qfOf D).
Definition cut_tab := cut_num N (N-2) (indexC r) m _ hx qx D _ _ K7 V Q0 B K KM R3 : forall j,j<=indexC r -> (tz D j<mz hx D j)%Z -> cutL j=true -> kindL j (fun _=>lin3x12_guard.cutFront (qfOf D j)).
Definition tie_tab := tie_num N (N-2) (indexC r) m _ hx qx D _ _ K7 V Q0 B K KM R3 : forall j,j<=N-2 -> tz D j=mz hx D j -> kindL j (lin3x20_guard.tieFront3 (qfOf D j)).
Definition above_tab := above_num N (N-2) (indexC r) m _ hx qx D _ _ K7 V Q0 B K KM R3 : forall j,indexC r<j<=N-2 -> kindL j (lin3x20_guard.tieFront3 (qfOf D j)).
Theorem table_tab ff : (forall j,j<=N-2 -> kindL j (ff j)) -> lin3xg2_free.lastG ff 0 (S (N-2)) (lin3x12_guard.cutFront (Z.to_nat qx))=lin3f27_link.F1 -> lin3xg2_kind.rowsFact N m CR QE.
Proof. exact (table_sound N (N-2) (indexC r) m _ hx qx D _ _ K7 V Q0 B K KM Lf Lim R3 Room Cap CR QE Late EC EQ ff). Qed.
Theorem dates_tab : (forall j,j<=indexC r -> kindZ hx D j=true -> cutL j=true) -> frontM (N-2) hx qx D=true -> lin3xg2_kind.rowsFact N m CR QE.
Proof. exact (dates_sound N (N-2) (indexC r) m _ hx qx D _ _ K7 V Q0 B K KM Lf Lim R3 Room Cap CR QE Late EC EQ). Qed.
End Tab.
