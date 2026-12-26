(* lin3ya8_z_xu5_line: lin3xu5_line over the base of lin3ya0: NO LEVEL CAP.  Written by work/lin3ya8/gen.py: only the items that depend on them and that the base lacks; the rest is imported. *)
From L3 Require lin3e221_blocks lin3e35_kap.
From L3 Require lin3e395_band lin3h92_meter lin3h94_tail lin3v20_room lin3xs6_z_x07_site.
From L3 Require Import lin3e83_law.
From Coq Require Import Znumtheory Zpow_facts.
From L3 Require Import lin3e92_inv.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e36_res lin3e221_loop lin3e227_relay lin3h05_origin lin3e137_cnt.
Import ListNotations.
From L3 Require lin3ya3_z_xt6_route lin3f27_link.
From L3 Require lin3ya3_z_xt6_route lin3ya8_z_xt4_gap lin3xu5_head lin3ya8_z_xu5_route lin3x75_tail lin3x32_one lin3e709_walk.
From L3 Require Import lin3xu5_line.
Local Open Scope nat_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Opaque balanceAt.
Local Open Scope nat_scope.
Local Open Scope nat_scope.
Local Notation lastTurnL := lin3h92_meter.lastTurnL.
Local Notation wid n := (fun FbN=>lin3e395_band.initial_width (S n) FbN).
Local Notation PK := lin3e35_kap.PK.
Local Notation P0K := lin3e35_kap.P0K.
Section One.
Variables (n:nat).
Local Notation ka := (level n).
Local Notation QL := (lastTurnL ka).
Local Notation kk := (lin3h05_origin.pairsO true QL).
Local Notation jj := (lin3e227_relay.nextEight (lin3h05_origin.indexO true QL+8)).
Local Notation dd := (lin3e227_relay.twoExtra (S (S (lin3h05_origin.countO true QL)))).
Local Notation uu := (lin3h94_tail.turnsLeftO true (S n) kk).
Definition frontLean : lin3f27_link.front := if Nat.even uu then lin3f27_link.FV else lin3f27_link.FE.
Theorem pass_one_lean : ka mod 4=1 -> 9<=ka -> lin3h05_origin.first_dateO true ka<=QL ->
 ~lin3e221_blocks.enables ka jj dd -> lin3xu5_head.leanHeadO true n kk dd ->
 lin3xs6_z_x07_site.passF n (wid n) frontLean (lin3x32_one.qeOne n).
Proof.
 intros Irr K FD Bad Lh FbN Rr c Bs.
 destruct (lin3v20_room.stop_room n Irr K) as (Ev & Lc & Count & _ & Fit & _ & U4 & _).
 destruct (lin3x75_tail.tail_oneO_any true n FbN QL Rr c FD Count Fit Bad Bs) as (s & x & mid & Run1 & Gt & Cd & Tl).
 pose proof (lin3ya8_z_xu5_route.one_route true n (lin3ya3_z_xt6_route.route_even true n Ev Lc) QL FbN s x Rr FD Count Gt Cd Bad Lh U4 mid Tl) as (dst & Run2 & Md).
 exists dst,3. split;[exact (evstep_progress_trans _ _ _ _ Run1 Run2)|]. split;[left;reflexivity|].
 unfold lin3ya8_z_xt4_gap.gapP in Md.
 rewrite (lin3ya8_z_xu5_route.gapW_side true n (lin3ya3_z_xt6_route.route_even true n Ev Lc) uu dd eq_refl ltac:(unfold lin3e227_relay.twoExtra;clear;lia)) in Md.
 assert (W:lin3ya8_z_xu5_route.oneW (lin3ya3_z_xt6_route.route_even true n Ev Lc) uu dd=lin3x32_one.qeOne n).
 { unfold lin3ya8_z_xu5_route.oneW,lin3ya3_z_xt6_route.route_even,lin3x32_one.qeOne. cbn [lin3ya3_z_xt6_route.rt_w]. unfold lin3h94_tail.tailSeedO. rewrite Ev,Lc. clear. lia. }
 rewrite W in Md. unfold frontLean.
 change (lin3e709_walk.lastSide (lin3ya3_z_xt6_route.rt_f (lin3ya3_z_xt6_route.route_even true n Ev Lc)) uu) with (xorb false (Nat.even uu)) in Md.
 destruct (Nat.even uu);exact Md.
Qed.
End One.
