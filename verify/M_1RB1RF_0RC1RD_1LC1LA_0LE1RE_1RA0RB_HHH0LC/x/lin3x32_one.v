From L3 Require lin3e221_blocks lin3e257_budget lin3e395_band lin3f27_link lin3h92_meter lin3h94_tail lin3i39_rows lin3i44_route lin3v20_room lin3x03_ltwo lin3x03_tape lin3x07_short lin3x07_site.
From L3 Require Import lin3e83_law.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e35_kap.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e36_res lin3e221_loop lin3e227_relay lin3h05_origin.
Import ListNotations.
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
 lin3x07_site.passF n (wid n) frontOne qeOne.
Proof.
 intros Irr K FD (Bad & Full) FbN Rr c Bs.
 destruct (lin3v20_room.stop_room n Irr K) as (Ev & Lc & Count & _ & Fit & _ & U4 & _).
 destruct (lin3i44_route.met_tail_entered true n FbN QL Rr c Ev Lc FD Count Fit Bad Full U4 Bs) as (dst & q & c' & Run & Sz & Rc & En).
 assert (Eq:q=qeOne) by (unfold qeOne;clear - Sz;lia). subst q.
 exists dst,c'. split;[exact Run|]. split.
 - destruct Rc as [E|[B E]];[left;exact E|right;split;[|exact E]]. unfold frontOne. rewrite B. reflexivity.
 - unfold frontOne. replace (lin3x03_tape.slack (lin3i39_rows.entryFront (Nat.even uu))) with 0 by (destruct (Nat.even uu);reflexivity).
   rewrite Nat.add_0_r. exact (lin3x03_tape.entered_inst _ _ _ _ _ _ _ En).
Qed.
End One.
Lemma turns_step n a : 9<=level n -> level n mod 4=1 -> a<=2 ->
 lin3h94_tail.turnsLeftO true (S n) (a+lin3h05_origin.pairsO true (lastTurnL (level n)))=
 lin3h94_tail.turnsLeftO true (S n) (S (S (lin3h05_origin.pairsO true (lastTurnL (level n)))))+(2-a).
Proof.
 intros K Irr A. destruct (lin3v20_room.stop_room n Irr K) as (_ & Lc & _ & Rm & _).
 revert Rm. generalize (lin3h05_origin.pairsO true (lastTurnL (level n))). intros h Rm.
 destruct (lin3h94_tail.turns_specO true (S n) (a+h) ltac:(lia)) as (_ & E1).
 destruct (lin3h94_tail.turns_specO true (S n) (S (S h)) ltac:(lia)) as (_ & E2).
 rewrite Lc in E1,E2. lia.
Qed.
Theorem size_one n : 9<=level n -> level n mod 4=1 -> qeOne n=lin3x07_short.qeShort n.
Proof.
 intros K Irr. pose proof (turns_step n 0 K Irr ltac:(lia)) as E. cbn [Nat.add Nat.sub] in E.
 unfold qeOne,lin3x07_short.qeShort. rewrite E. clear E. ring.
Qed.
Theorem size_two n : 9<=level n -> level n mod 4=1 -> lin3x03_ltwo.qeTwo n=lin3x07_short.qeShort n.
Proof.
 intros K Irr. pose proof (turns_step n 1 K Irr ltac:(lia)) as E. cbn [Nat.add Nat.sub] in E.
 unfold lin3x03_ltwo.qeTwo,lin3x07_short.qeShort. rewrite E. clear E. ring.
Qed.
Theorem even_one n : 9<=level n -> level n mod 4=1 ->
 Nat.even (lin3h94_tail.turnsLeftO true (S n) (lin3h05_origin.pairsO true (lastTurnL (level n))))=
 Nat.even (lin3h94_tail.turnsLeftO true (S n) (S (S (lin3h05_origin.pairsO true (lastTurnL (level n)))))).
Proof.
 intros K Irr. pose proof (turns_step n 0 K Irr ltac:(lia)) as E. cbn [Nat.add Nat.sub] in E. rewrite E.
 rewrite Nat.even_add. destruct (Nat.even _);reflexivity.
Qed.
