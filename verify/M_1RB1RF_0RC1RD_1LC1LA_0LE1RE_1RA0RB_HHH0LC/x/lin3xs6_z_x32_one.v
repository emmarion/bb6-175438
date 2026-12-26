(* lin3xs6_z_x32_one: lin3x32_one WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3x32_one. *)
From L3 Require lin3e221_blocks lin3e257_budget lin3e395_band lin3f27_link lin3xs6_z_f27_link lin3h92_meter lin3h94_tail lin3i39_rows lin3i44_route lin3xs6_z_i44_route lin3v20_room lin3x03_ltwo lin3xs6_z_x03_ltwo lin3x03_tape lin3xs6_z_x03_tape lin3x07_short lin3xs6_z_x07_short lin3x07_site lin3xs6_z_x07_site.
From L3 Require Import lin3e83_law.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e35_kap.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e36_res lin3e221_loop lin3e227_relay lin3h05_origin.
Import ListNotations.
From L3 Require Import lin3x32_one.
Local Open Scope nat_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Opaque balanceAt.
Local Open Scope nat_scope.
Local Notation lastTurnL := lin3h92_meter.lastTurnL.
Local Open Scope nat_scope.
Local Notation wid n := (fun FbN=>lin3e395_band.initial_width (S n) FbN).
Section One.
Variables (n:nat) (CR:nat) (rootRow:lin3e257_budget.fields).
Local Notation ka := (level n).
Local Notation QL := (lastTurnL ka).
Local Notation kk := (lin3h05_origin.pairsO true QL).
Local Notation jj := (lin3e227_relay.nextEight (lin3h05_origin.indexO true QL+8)).
Local Notation dd := (lin3e227_relay.twoExtra (S (S (lin3h05_origin.countO true QL)))).
Local Notation uu := (lin3h94_tail.turnsLeftO true (S n) kk).
Local Notation ii := (lin3e36_res.i0K ka+(lin3h94_tail.trailIndexO ka true kk-2)).
Definition oneBand : Prop := ~lin3e221_blocks.enables ka jj dd /\ (4*2^pK ka<=3840*Yq ka ii (2+dd))%Z.
Definition frontOne : lin3f27_link.front := lin3i39_rows.entryFront (Nat.even uu).
Definition qeOne : nat := PK ka+4+uu*(PK ka+3)+dd.
Theorem pass_oneF : ka mod 4=1 -> 9<=ka -> lin3h05_origin.first_dateO true ka<=QL -> oneBand ->
 lin3xs6_z_x07_site.passF n (wid n) frontOne qeOne.
Proof.
 intros Irr K FD (Bad & Full) FbN Rr c Bs.
 destruct (lin3v20_room.stop_room n Irr K) as (Ev & Lc & Count & _ & Fit & _ & U4 & _).
 destruct (lin3xs6_z_i44_route.met_tail_entered true n FbN QL Rr c Ev Lc FD Count Fit Bad Full U4 Bs) as (dst & q & c' & Run & Sz & Rc & En).
 assert (Eq:q=qeOne) by (unfold qeOne;clear - Sz;lia). subst q.
 exists dst,c'. split;[exact Run|]. split.
 - destruct Rc as [E|[B E]];[left;exact E|right;split;[|exact E]]. unfold frontOne. rewrite B. reflexivity.
 - unfold frontOne. replace (lin3x03_tape.slack (lin3i39_rows.entryFront (Nat.even uu))) with 0 by (destruct (Nat.even uu);reflexivity).
   rewrite Nat.add_0_r. exact (lin3xs6_z_x03_tape.entered_inst _ _ _ _ _ _ _ En).
Qed.
End One.
