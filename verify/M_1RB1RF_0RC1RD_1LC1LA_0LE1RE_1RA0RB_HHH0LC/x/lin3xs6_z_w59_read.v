(* lin3xs6_z_w59_read: lin3w59_read WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3w59_read. *)
From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3b2_rle lin3e20_zone lin3e221_loop lin3e223_place lin3e257_measured lin3e35_kap lin3e368_origin lin3e456_mar lin3e504_hist lin3e659_bound lin3e699_guard lin3e700_space lin3e701_range lin3e705_end lin3e705_gate lin3e707_token lin3e712_rest lin3e714_train lin3xs6_z_e714_train lin3e715_saved lin3e787_site lin3e787_stop lin3e787_visit lin3e91_chain lin3f27_link lin3xs6_z_f27_link lin3h97_link lin3xs6_z_h97_link lin3i03_front lin3xs6_z_i03_front lin3i03_meter lin3i05_law lin3i08_pass lin3xs6_z_i08_pass lin3i08_root lin3xs6_z_i08_root lin3r_rules lin3v06_coarse lin3w59_tail lin3w59_word lin3xs6_z_w59_word.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle lin3e20_zone lin3e659_bound.
Import ListNotations.
From L3 Require Import lin3e221_loop lin3e223_place lin3e257_measured lin3e504_hist.
From L3 Require Import lin3e91_chain lin3e699_guard lin3e700_space lin3e712_rest.
From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require Import lin3e221_loop.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle lin3e20_zone.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e35_kap lin3e223_place lin3e91_chain.
Import ListNotations.
From L3 Require Import lin3e700_space.
From L3 Require Import lin3e91_chain lin3e699_guard lin3e712_rest lin3e787_visit.
From L3 Require Import lin3e787_stop.
From L3 Require Import lin3e223_place lin3e368_origin lin3e35_kap lin3e700_space lin3e705_end lin3e787_site lin3e91_chain lin3e787_stop.
From L3 Require Import lin3e504_hist lin3e91_chain lin3e787_site lin3e700_space lin3e705_gate lin3e712_rest.
From L3 Require Import lin3w59_read.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque wideMarker lin3e573_order.valueAt lin3e678_scale.dropScale lin3e227_upper.tollL.
Local Open Scope nat_scope.
Local Opaque lin3e671_law.rootDate.
Local Open Scope nat_scope.
Local Opaque lin3e669_align.rootLen lin3e594_prefix.passGaps.
Local Open Scope nat_scope.
Local Opaque lin3e696_room.lastRoom lastTurn lin3e716_iter.rearAfter lin3e716_seed.rootSeed.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque upperP.
Local Open Scope nat_scope.
Local Opaque lastTurn lastRear previousGaps.
Local Open Scope nat_scope.
Local Opaque lin3e786_switch.secondToll lin3e787_pair.pairSite lin3e787_shift.beforeShift.
Local Open Scope nat_scope.
Local Transparent lin3e787_pair.pairSite lin3e787_shift.beforeShift.
Local Opaque lin3f01_enter.trainRuns lin3f01_enter.olderRuns lin3f01_enter.trailIndex lin3f01_trail.tailAt lin3f01_trail.headFits.
Local Open Scope nat_scope.
Local Notation wideMarker := lin3e659_bound.wideMarker.
Local Transparent upperP.
Theorem switch_reading n U (src:Q*tape) :
 let m:=S n in let k:=level n in let q:=lastTurn k in
 let u:=turnsLeft m (lin3e705_gate.tailPairs q) in
 let j:=wideMarker (lowD k 3) (lin3e504_hist.due k 0) q in
 k mod 4=2 -> 7<=k -> chooseStop k q=MergeFour -> switchBand k q -> 4<=u -> Nat.even u=false -> 0<j ->
 qeSw n+j+1<=lin3e714_train.limit (upperP k) -> lin3xs6_z_w59_word.collideAt n q -> lin3e787_site.siteAt n U src ->
 exists dst,src -[tm]->+ dst /\
  lin3i03_meter.metAt (lin3i08_pass.startMeter m (Fb1R m)) m
   (lin3xs6_z_h97_link.frontS 9 (upperP k) lin3f27_link.FE (qeSw n+j)) (den (lastRear k U)) dst.
Proof.
 cbv zeta. intros K4 K7 Stop Band U4 Ue J0 Lim Coll Site.
 pose proof Site as (_ & _ & Test & Sel).
 rewrite Stop in Test,Sel. cbn [lin3e787_site.selected] in Sel.
 destruct (lin3i05_law.two_left n K4) as (Ev & Two).
 destruct (lin3v06_coarse.coarse_turn n (level n-7) ltac:(lia)) as (_ & _ & Cnt).
 pose proof (lin3e700_space.room_to_cross n K7) as Room. cbv zeta in Room.
 destruct (lin3w59_tail.tail_switch_bandX n _ _ src Room Test Cnt Band Sel) as (mid & R1 & SX).
 destruct (lin3xs6_z_w59_word.switch_pass_word n _ _ mid Ev Two Room Cnt Test U4 Ue Coll SX) as (mid2 & R2 & At).
 destruct (lin3e715_saved.saved_gaps (level n) (lastTurn (level n)) K7) as (Len & Tg). cbv zeta in Len.
 pose proof (proj1 (lin3e707_token.large_scale (level n) ltac:(lia))) as Big.
 assert (P0:128<=upperP (S (S n)+2)).
 { change (S (S n)+2) with (level n). unfold upperP,Pnx,PK. lia. }
 change (upperP (level n)) with (upperP (S (S n)+2)) in Tg,Lim,At.
 unfold qeSw in Lim|-*. cbv zeta in Lim|-*.
 set (S0:=lin3e456_mar.sweep_size (S n)+5*PK (level n)+16+turnsLeft (S n) (lin3e705_gate.tailPairs (lastTurn (level n)))*(PK (level n)+3)+(3+2*(lastTurn (level n)+2))) in At.
 assert (Q64:64<=S0) by (unfold S0,PK;lia).
 rewrite <-Len in Lim,J0|-*.
 destruct (previousGaps (level n) (lastTurn (level n))) as [|g gs'];[cbn [length] in J0;lia|].
 inversion Tg as [|x xs Tg1 Tg2]. subst x xs. cbn [length] in Lim|-*.
 assert (L1:S0<=lin3e714_train.limit (upperP (S (S n)+2))) by (unfold S0;lia).
 assert (L2:S0+length gs'<=lin3e714_train.limit (upperP (S (S n)+2))) by (unfold S0;lia).
 destruct (lin3xs6_z_i08_root.met_turn _ (S n) S0 g gs' _ mid2 P0 Tg1 Q64 L1 At) as (d1 & R3 & Pa1).
 destruct (lin3xs6_z_i08_root.met_gaps _ (S n) S0 gs' _ d1 P0 Tg2 Q64 L2 Pa1) as (d2 & R4 & Pa2).
 unfold S0 in Pa2.
 exists d2. split;[exact (progress_evstep_trans _ _ _ _ R1 (progress_evstep _ _ _ (progress_evstep_trans _ _ _ _ R2 (evstep_trans _ _ _ _ R3 R4))))|].
 match goal with |- context[lin3xs6_z_h97_link.frontS _ _ _ ?a] =>
   match type of Pa2 with lin3xs6_z_i03_front.passedM _ _ _ ?b _ _ _ => replace a with b by lia end end.
 exact Pa2.
Qed.
