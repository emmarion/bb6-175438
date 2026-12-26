(* lin3xs6_z_xg0_pass: lin3xg0_pass WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3xg0_pass. *)
From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3b2_rle lin3e20_zone lin3e221_loop lin3e223_place lin3e257_measured lin3e35_kap lin3e368_origin lin3e456_mar lin3e504_hist lin3e659_bound lin3e699_guard lin3e700_space lin3e701_range lin3e705_end lin3e705_gate lin3e707_token lin3e712_rest lin3e714_train lin3xs6_z_e714_train lin3e715_saved lin3e787_site lin3e787_stop lin3e787_visit lin3e91_chain lin3f27_link lin3xs6_z_f27_link lin3h97_link lin3xs6_z_h97_link lin3i03_front lin3xs6_z_i03_front lin3i03_meter lin3i05_law lin3i08_pass lin3xs6_z_i08_pass lin3i08_root lin3xs6_z_i08_root lin3r_rules lin3v06_coarse lin3w59_tail lin3w59_word lin3xs6_z_w59_word lin3w59_read lin3xs6_z_w59_read lin3w60_step lin3xs6_z_w60_step lin3ex4_pass lin3xs6_z_ex4_pass lin3x05_site lin3w23_marker lin3w11_size lin3xs6_z_w11_size lin3v08_fold lin3xs6_z_v08_fold lin3e83_law.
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
From L3 Require Import lin3xg0_pass.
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
Theorem switch_rear n rear (src:Q*tape) :
 let m:=S n in let k:=level n in let q:=lastTurn k in
 let u:=turnsLeft m (lin3e705_gate.tailPairs q) in
 let j:=wideMarker (lowD k 3) (lin3e504_hist.due k 0) q in
 k mod 4=2 -> 7<=k -> chooseStop k q=MergeFour -> lin3w59_read.switchBand k q -> 4<=u -> Nat.even u=false -> 0<j ->
 lin3w59_read.qeSw n+j+1<=lin3e714_train.limit (upperP k) -> lin3xs6_z_w59_word.collideAt n q ->
 lin3e787_stop.stopSpec k (20+8*(q+2)) (3+2*(q+2)) MergeFour -> lin3e787_pair.pairSite n q rear MergeFour src ->
 exists dst,src -[tm]->+ dst /\
  lin3i03_meter.metAt (lin3i08_pass.startMeter m (Fb1R m)) m
   (lin3xs6_z_h97_link.frontS 9 (upperP k) lin3f27_link.FE (lin3w59_read.qeSw n+j)) (den rear) dst.
Proof.
 cbv zeta. intros K4 K7 Stop Band U4 Ue J0 Lim Coll Test Sel.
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
 unfold lin3w59_read.qeSw in Lim|-*. cbv zeta in Lim|-*.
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
Local Opaque upperP.
Theorem switch_pass n0 z : let n:=S n0 in let k:=level n in let q:=lastTurn k in
 k=z+7 -> 1<=z -> (64<=lin3e83_law.pK k)%Z -> k mod 4=2 -> chooseStop k q=MergeFour -> lin3w59_read.switchBand k q -> lin3xs6_z_w59_word.collideAt n q ->
 Nat.even (turnsLeft (S n) (lin3e705_gate.tailPairs q))=false ->
 exists M fr qe h,lin3xs6_z_ex4_pass.both n M fr qe /\ lin3ex4_pass.sizeP n z M fr qe h.
Proof.
 intros n k q Kz Z1 P64 K4 Stop Band Coll Ue. assert (K:7<=k) by (clear - Kz;lia). assert (N4:4<=n) by (clear - Kz Z1;unfold k,level in Kz;lia).
 pose proof (lin3w23_marker.last_marker k K P64) as Lq. fold q in Lq.
 pose proof (lin3xs6_z_w60_step.switch_room n z Kz) as Rm. cbv zeta in Rm. fold k q in Rm.
 pose proof (lin3w60_step.uS_four n z Kz) as U4. unfold lin3w60_step.uS in U4. fold k q in U4.
 exists (lin3i08_pass.startMeter (S n) (Fb1R (S n))),lin3f27_link.FE,(lin3w59_read.qeSw n),(20+4*q).
 split;[split|].
 - unfold lin3xs6_z_v15_faceg.lastPass. cbv zeta. intros U c Site. fold k q. pose proof Site as (_ & _ & Test & Sel). fold k q in Test,Sel. rewrite Stop in Test,Sel. cbn [selected] in Sel.
   exact (switch_rear n _ c K4 K Stop Band U4 Ue Lq Rm Coll Test Sel).
 - unfold lin3xs6_z_x05_pass.lastPassO. cbv zeta. intros U c Site. fold k q. pose proof Site as (_ & Test & Sel). fold k q in Test,Sel. rewrite Stop in Test,Sel. cbn [selected] in Sel.
   exact (switch_rear n _ c K4 K Stop Band U4 Ue Lq Rm Coll Test Sel).
 - pose proof (lin3ex4_pass.sweep_le n N4) as Sw. fold k in Sw. pose proof (lin3w60_step.uS_uT n z Kz) as Eu. unfold lin3w60_step.uS in Eu. fold k q in Eu.
   unfold lin3ex4_pass.sizeP. cbv zeta. fold k q. change (turnsLeft (S n) (20+4*q)) with (turnsLeft (S n) (20+4*lastTurn (level n))).
   replace (turnsLeft (S n) (20+4*lastTurn (level n))) with (lin3v08_fold.uT n) by (unfold lin3v08_fold.uT;f_equal;lia).
   assert (Eq:lin3w59_read.qeSw n=lin3e456_mar.sweep_size (S n)+5*PK k+15+turnsLeft (S n) (lin3e705_gate.tailPairs q)*(PK k+3)+(3+2*(q+2))) by reflexivity.
   rewrite Eq,Eu,Nat.mul_add_distr_r. generalize dependent (turnsLeft (S n) (lin3e705_gate.tailPairs q)*(PK k+3)). generalize dependent (lin3e456_mar.sweep_size (S n)). clearbody q.
   split;[discriminate|]. split;[lia|]. split;[lia|]. split;[lia|]. split;[lia|]. exact (lin3ex4_pass.cap_pinch n0 z K4 N4).
Qed.
