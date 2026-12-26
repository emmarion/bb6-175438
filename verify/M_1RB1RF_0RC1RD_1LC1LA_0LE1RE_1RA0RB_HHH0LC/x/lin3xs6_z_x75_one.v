(* lin3xs6_z_x75_one: lin3x75_one WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3x75_one. *)
From L3 Require lin3e221_blocks lin3e267_class lin3e395_band lin3e514_deficit lin3f27_fold lin3h32_line lin3h81_after lin3h92_meter lin3h94_tail lin3i39_rows lin3v20_room lin3x03_tape lin3xs6_z_x03_tape lin3x07_short lin3xs6_z_x07_short lin3x07_site lin3xs6_z_x07_site lin3x32_one lin3xs6_z_x32_one lin3x75_pass lin3xs6_z_x75_pass.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e221_loop lin3e93_sweep lin3e227_relay lin3h05_origin lin3e20_zone lin3e34_tr.
Import ListNotations.
From L3 Require Import lin3e41_fin lin3e288_reserve lin3e525_tick.
From L3 Require Import lin3h36_four lin3h42_rect lin3h48_s7 lin3h51_adm lin3h40_route.
From L3 Require Import lin3x75_one.
Local Open Scope nat_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Opaque balanceAt.
Local Open Scope nat_scope.
Local Notation ka9 := (level 5).
Local Notation up9 := (lin3e514_deficit.upstairs (level 5)).
Local Notation d9 := (lin3e41_fin.d3K (level 5) 0 0 0).
Local Notation d5 := (lin3e267_class.d5K (level 5) 0 0 0).
Local Notation e6 := (towerD (level 5) 3 0 0 0).
Local Notation e7 := (towerD (level 5) 4 0 0 0).
Local Notation P4 := (Pnx up9).
Local Notation P5 := (Pnx (Pnx up9)).
Local Notation P6 := (Pnx (Pnx (Pnx up9))).
Local Notation P7 := (Pnx (Pnx (Pnx (Pnx up9)))).
Local Notation e3 := (e4 (level 5) 0).
Local Notation lv := lin3e34_tr.lvOf.
Local Notation readyGap := lin3e525_tick.readyGap.
Local Notation rich := lin3e288_reserve.rich.
Local Notation ladderG := lin3h32_line.ladderG.
Local Notation firstL := lin3h48_s7.firstL.
Local Notation KVk := lin3e93_sweep.KV.
Local Notation KEk := lin3e93_sweep.KE.
Local Notation K1k := lin3e93_sweep.K1.
Local Notation carriesR := lin3h40_route.carriesR.
Local Notation rowRect := lin3h42_rect.rowRect.
Local Notation w8 := (towerD (level 5) 5 0 0 0).
Local Open Scope nat_scope.
Local Notation farT := lin3h81_after.farT.
Local Notation rowsRuns := lin3f27_fold.rowsRuns.
Local Notation lastTurnL := lin3h92_meter.lastTurnL.
Local Open Scope nat_scope.
Local Notation wid n := (fun FbN=>lin3e395_band.initial_width (S n) FbN).
Section One.
Variables (n:nat).
Local Notation ka := (level n).
Local Notation QL := (lastTurnL ka).
Local Notation kk := (lin3h05_origin.pairsO true QL).
Local Notation jj := (lin3e227_relay.nextEight (lin3h05_origin.indexO true QL+8)).
Local Notation dd := (lin3e227_relay.twoExtra (S (S (lin3h05_origin.countO true QL)))).
Local Notation uu := (lin3h94_tail.turnsLeftO true (S n) kk).
Theorem pass_oneF_odd : ka mod 4=1 -> 9<=ka -> lin3h05_origin.first_dateO true ka<=QL ->
 ~lin3e221_blocks.enables ka jj dd -> Nat.even uu=false ->
 lin3xs6_z_x07_site.passF n (wid n) (lin3xs6_z_x32_one.frontOne n) (lin3xs6_z_x32_one.qeOne n).
Proof.
 intros Irr K FD Bad Od FbN Rr c Bs.
 destruct (lin3v20_room.stop_room n Irr K) as (Ev & Lc & Count & _ & Fit & _ & U4 & _).
 destruct (lin3xs6_z_x75_pass.met_tail_entered_odd true n FbN QL Rr c Ev Lc FD Count Fit Bad Od U4 Bs) as (dst & q & c' & Run & Sz & Rc & En).
 assert (Eq:q=lin3xs6_z_x32_one.qeOne n) by (unfold lin3xs6_z_x32_one.qeOne;clear - Sz;lia). subst q.
 exists dst,c'. split;[exact Run|]. split;[left;exact Rc|].
 unfold lin3xs6_z_x32_one.frontOne. replace (lin3x03_tape.slack (lin3i39_rows.entryFront (Nat.even uu))) with 0 by (destruct (Nat.even uu);reflexivity).
 rewrite Nat.add_0_r. exact (lin3xs6_z_x03_tape.entered_inst _ _ _ _ _ _ _ En).
Qed.
End One.
