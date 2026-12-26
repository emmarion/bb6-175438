(* lin3ya0_z_xg2_table: lin3xg2_table, NO LEVEL CAP and THE NUMBER WIDTH A PARAMETER (class lin3ya0_width.Width).  Written by work/lin3ya0/gen.py: only the items that depend on them; the rest is imported. *)
From Coq Require Import List Arith Lia ZArith.
Import ListNotations.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e221_loop lin3y01h_cap lin3ex6u_y01h_free lin3xs6_z_ex6u_y01h_free lin3ex6u_base lin3xs6_z_ex6u_base lin3ya0_z_ex6u_base.
From L3 Require lin3ex6_open lin3h17_e546_gate lin3h05_origin lin3f27_link lin3xs6_z_f27_link lin3x12_guard lin3xs6_z_x12_guard lin3x20_guard lin3xg2_free lin3xs6_z_xg2_free lin3x32_frame lin3xs6_z_x32_frame lin3v05_end lin3i22_rear lin3w48_c_y01g_num lin3ya0_z_w48_c_y01g_num lin3w48_c_y01g_fast lin3ya0_z_w48_c_y01g_fast lin3w48_fast lin3ya0_z_w48_fast lin3ex6u_fast lin3ya0_z_ex6u_fast lin3xg2_kind lin3xs6_z_xg2_kind lin3xg2_rows.
From L3 Require Import lin3xe5_num lin3ya0_z_xe5_num lin3xf2_free lin3xs6_z_xf2_free lin3xf2_num lin3ya0_z_xf2_num lin3xg2_num lin3ya0_z_xg2_num lin3xg2_level lin3ya0_z_xg2_level lin3xg2_root lin3ya0_z_xg2_root.
From L3 Require lin3xs6_rel lin3ya0_width.
From L3 Require Import lin3xg2_table.
Section WidthS.
Context {wdt:lin3ya0_width.Width}.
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
Variables m CR QE : nat.
Hypothesis K : 9<=level N<=level N.
Hypothesis V : Z.of_nat m=lM r.
Hypothesis Lf : lin3ex6_open.openReady (level N).
Hypothesis Lim : forall Q,Q<=4*m+11 -> @lin3h17_e546_gate.rootLimit true (level N) Q.
Hypothesis Room : forall Q,Q<=4*m+11 -> lin3h05_origin.roomAtO true N Q.
Hypothesis Cap : (Z.of_nat (level N)<=Z.of_nat (level N))%Z.
Hypothesis Late : CR<S QE.
Hypothesis EC : Z.of_nat CR=startZ r.
Hypothesis EQ : Z.of_nat QE=endZ r.
Hypothesis B : baseL=true.
Let KM : level N=N-2+6. Proof. clear - K. unfold level in *. lia. Qed.
Let K7 : 7<=level N. Proof. clear - K. lia. Qed.
Let Q0 := quo_range (lU r).
Definition three_tab : threeL=true -> lin3xg2_rows.rowThree N (HfOf D) (qfOf D) := three_num N (N-2) (indexC r) m _ hx qx D _ _ K7 V Q0 B K Lf Lim.
Hypothesis R3 : lin3xg2_rows.rowThree N (HfOf D) (qfOf D).
Theorem dates_tab : (forall j,j<=indexC r -> kindZ hx D j=true -> cutL j=true) -> frontM (N-2) hx qx D=true -> lin3xs6_z_xg2_kind.rowsFact N m CR QE.
Proof. exact (dates_sound N (N-2) (indexC r) m _ hx qx D _ _ K7 V Q0 B K KM Lf Lim R3 Room CR QE Late EC EQ). Qed.
End Tab.
End WidthS.
