(* lin3xs6_z_xb4_stop: lin3xb4_stop WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3xb4_stop. *)
From L3 Require lin3e227_upper lin3e257_budget lin3e257_measured lin3e259_index lin3e267_class lin3e395_band lin3e514_deficit lin3e573_order lin3e594_prefix lin3e659_bound lin3e707_token lin3e714_train lin3xs6_z_e714_train lin3e716_iter lin3e716_rear lin3e717_paid lin3e727_six lin3xs6_z_e727_six lin3f27_fold lin3f27_link lin3xs6_z_f27_link lin3h32_line lin3h81_after lin3h92_meter lin3h94_tail lin3h97_link lin3xs6_z_h97_link lin3i03_meter lin3i39_walk lin3xs6_z_i39_walk lin3i44_pass lin3xs6_z_i44_pass lin3v20_room lin3x07_cross lin3xs6_z_x07_cross lin3x07_ffold lin3xs6_z_x07_ffold lin3x07_four lin3xs6_z_x07_four lin3x07_fser lin3x07_ftail lin3x07_site lin3xs6_z_x07_site lin3x92_scan lin3xs6_z_x92_scan.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b2_rle lin3e35_kap.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e221_loop lin3e93_sweep lin3e223_place lin3e227_relay lin3h05_origin lin3e137_cnt lin3h15_e504_hist lin3e41_tow lin3e20_zone lin3e34_tr.
Import ListNotations.
From L3 Require Import lin3e41_fin lin3e288_reserve lin3e525_tick.
From L3 Require Import lin3h36_four lin3h42_rect lin3h48_s7 lin3h51_adm lin3h40_route.
From L3 Require Import lin3xb4_stop.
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
Section Zero.
Variables (n:nat) (CR:nat) (rootRow:lin3e257_budget.fields).
Local Notation ka := (level n).
Local Notation up := (upperP (level n)).
Local Notation d0 := (lin3e257_measured.lowD ka 3).
Local Notation r0 := (@lin3h15_e504_hist.due true ka 0).
Local Notation mR := (lin3e259_index.markerAt 2 CR).
Local Notation QL := (lastTurnL ka).
Local Notation kk := (lin3h05_origin.pairsO true QL).
Local Notation jj := (lin3e227_relay.nextEight (lin3h05_origin.indexO true QL+8)).
Local Notation dd := (lin3e227_relay.twoExtra (S (S (lin3h05_origin.countO true QL)))).
Local Notation hh := (S (S (S (S kk)))).
Local Notation aa := (lin3h94_tail.trailIndexO ka true hh).
Local Notation u4 := (lin3h94_tail.turnsLeftO true (S n) (S (S (S (S kk))))).
Local Notation x0 := (lin3e573_order.valueAt d0 r0 (S QL) 0).
Hypothesis K : 7<=ka.
Hypothesis RD : lin3x07_site.rootDatesV n CR.
Theorem line_stop_zero : ka mod 4=1 -> 9<=ka -> lin3xs6_z_x07_four.fourLift n ->
 lin3e659_bound.wideMarker d0 r0 (S QL)=0 -> (lin3e227_upper.tollL up<=x0)%Z ->
 lin3e717_paid.endBounds up (lin3xs6_z_x07_four.qeLift n+up+1) (Z.to_N (x0-lin3e227_upper.tollL up)) ->
 lin3xs6_z_x07_site.lineStopV n CR rootRow (wid n) (S QL) lin3f27_link.FE (lin3xs6_z_x07_four.qeLift n+up+3).
Proof.
 intros Irr K9 B J0 Toll Fee (Pos & Pf & Q0 & Lm) FbN ws X c H.
 pose proof (lin3xs6_z_x07_four.turns_four n Irr K9) as U4.
 pose proof RD as (Lim & Over & First & Late).
 destruct (lin3v20_room.stop_room n Irr K9) as (Ev & Lc & _ & Room2 & Fit & _).
 pose proof (lin3xs6_z_x07_cross.date_gate n CR K RD) as FD.
 assert (K3:3<=ka) by (clear - K;lia).
 assert (Big:128<=up).
 { pose proof (proj1 (lin3e707_token.large_scale ka K3)) as S1. revert S1. unfold upperP,Pnx,PK. generalize (P0K ka). clear. intros. lia. }
 destruct (lin3xs6_z_x07_site.last_shiftV n CR rootRow K Lim Over First Late FbN ws X c H) as (T1 & post1 & mid & Run1 & I1 & W1 & Bs).
 destruct (lin3xs6_z_x07_four.root_walk_next n CR rootRow K RD ws X T1 post1 I1 W1) as (Y & pre & T2 & post2 & Eq & Act & W2).
 unfold lin3e20_zone.denZ in Bs.
 destruct (lin3x07_ftail.tail_liftO true n FbN QL (runsZ up post1 T1) Y T2 pre post2 mid FD Room2 Fit B Bs
   ltac:(unfold lin3e20_zone.denZ;rewrite Eq;reflexivity) Act) as (g & mid2 & Run2 & Pay & Cap & Tl).
 pose proof B as ((_ & _ & _ & En & NoPay) & Va & _).
 destruct (lin3x07_fser.series_liftO true n QL g FD Room2 En NoPay Va Pay) as ((Ser & _ & Sm & _) & (_ & Xa & _ & _)).
 assert (N0:2*hh+4<=cntA (S n) true) by (clear - Room2;lia).
 destruct (lin3xs6_z_x07_ffold.fold_enteredO true n FbN hh aa (S (S dd)) g _ mid2 Ev Lc Ser Sm Xa N0 U4 Pay Cap Tl)
   as (mid3 & qe & c' & Run3 & Sz & (Q64 & _) & _ & _ & Et).
 assert (Eq2:qe=lin3xs6_z_x07_four.qeLift n) by (unfold lin3xs6_z_x07_four.qeLift;clear - Sz;lia). rewrite Eq2 in Et,Q64. clear Sz Eq2 qe.
 rewrite W2,(lin3xs6_z_x07_four.late_next n CR RD),J0,gaps_none in Et.
 unfold lin3xs6_z_i44_pass.enteredM in Et. cbn [trailRuns] in Et.
 set (z:=lin3xs6_z_x07_site.countV n CR (S QL)) in *.
 assert (Ez:lin3xs6_z_x07_site.rearV n CR rootRow (S (S QL)) (rowsRuns ws X)=lin3e716_rear.putRear d0 r0 (S QL) z (lin3xs6_z_x07_site.rearV n CR rootRow (S QL) (rowsRuns ws X))).
 { unfold lin3xs6_z_x07_site.rearV,z,lin3xs6_z_x07_site.countV. replace (S (S QL)-CR) with (S (S QL-CR)) by (clear - Late;lia).
   cbn [lin3e716_iter.rearAfter]. replace (CR+(S QL-CR)) with (S QL) by (clear - Late;lia). reflexivity. }
 rewrite Ez in Et.
 set (Rb:=lin3xs6_z_x07_site.rearV n CR rootRow (S QL) (rowsRuns ws X)) in *.
 assert (St:forall s,lin3xs6_z_i39_walk.entryR 9 (p4 (upperP (S (S n)+2))) (Nat.even u4) (lin3xs6_z_x07_four.qeLift n) c' s ->
   exists o len e,lin3i03_meter.StepM s o len e /\ lin3xs6_z_h97_link.frontS 9 up lin3f27_link.FE (lin3xs6_z_x07_four.qeLift n+up+3+z) e /\
    den (lin3e716_rear.putRear d0 r0 (S QL) z Rb) 0inf=o (den Rb 0inf)).
 { intros s Es.
   assert (F0:lin3xs6_z_e727_six.funding 9 (Nat.even u4) up (lin3xs6_z_x07_four.qeLift n) c' s).
   { unfold lin3xs6_z_e727_six.funding. unfold lin3xs6_z_i39_walk.entryR in Es. change (upperP (S (S n)+2)) with up in Es. destruct (Nat.even u4);exact Es. }
   assert (Lz:lin3xs6_z_x07_four.qeLift n+dP d0+4+z<=lin3e714_train.limit (dP d0)).
   { change (dP d0) with up. clear - Lm. lia. }
   destruct (lin3xs6_z_x92_scan.paid_zero d0 r0 9 (Nat.even u4) (S QL) z (lin3xs6_z_x07_four.qeLift n) c' s ltac:(clear;lia) Big J0 Pos Pf Q64 Lz Toll Fee F0)
     as (o0 & l0 & e0 & Run0 & M0 & D0).
   exists o0,l0,e0. split;[exact Run0|]. split.
   + change (dP d0) with up in M0. unfold lin3xs6_z_h97_link.frontS. unfold lin3xs6_z_e727_six.funding in M0. exact M0.
   + exact (D0 _). }
 destruct (lin3i03_meter.met_step _ _ _ _ _ _ mid3 St Et) as (dst & Run4 & At).
 exists dst. split;[exact (progress_evstep_trans _ _ _ _ (progress_trans _ _ _ _ (progress_trans _ _ _ _ Run1 Run2) Run3) Run4)|].
 unfold lin3xs6_z_x07_site.passedV. fold z. exact At.
Qed.
End Zero.
