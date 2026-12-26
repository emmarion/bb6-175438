(* lin3xs6_z_xi2_gap: lin3xi2_gap WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3xi2_gap. *)
From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3xi2_step lin3xs6_z_xi2_step lin3xi2_site lin3xi2_rear lin3ex4_pass lin3xs6_z_ex4_pass lin3xg0_pass lin3xs6_z_xg0_pass lin3b2_rle lin3e20_zone lin3e221_loop lin3e223_place lin3e257_measured lin3e35_kap lin3e368_origin lin3e456_mar lin3e504_hist lin3e659_bound lin3e699_guard lin3e700_space lin3e701_range lin3e705_end lin3e705_gate lin3e707_token lin3e712_rest lin3e714_train lin3xs6_z_e714_train lin3e715_saved lin3e787_site lin3e787_stop lin3e787_visit lin3e91_chain lin3f27_link lin3xs6_z_f27_link lin3h97_link lin3xs6_z_h97_link lin3i03_front lin3xs6_z_i03_front lin3i03_meter lin3i05_law lin3i08_pass lin3xs6_z_i08_pass lin3i08_root lin3xs6_z_i08_root lin3r_rules lin3v06_coarse lin3w59_tail lin3w59_word lin3xs6_z_w59_word lin3w59_read lin3xs6_z_w59_read lin3w60_step lin3xs6_z_w60_step lin3ex4_pass lin3xs6_z_ex4_pass lin3x05_site lin3w23_marker lin3w11_size lin3xs6_z_w11_size lin3v08_fold lin3xs6_z_v08_fold lin3e83_law.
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
From L3 Require Import lin3xi2_gap.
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
Theorem switch_passB n0 z : let n:=S n0 in let k:=level n in let q:=lastTurn k in
 k=z+7 -> 1<=z -> (64<=lin3e83_law.pK k)%Z -> k mod 4=2 -> chooseStop k q=MergeFour -> lin3w59_read.switchBand k q -> lin3xs6_z_w59_word.collideAt n q ->
 Nat.even (turnsLeft (S n) (lin3e705_gate.tailPairs q))=false ->
 exists M fr qe h,lin3xs6_z_xi2_step.lastPassB n M fr qe /\ lin3ex4_pass.sizeP n z M fr qe h.
Proof.
 intros n k q Kz Z1 P64 K4 Stop Band Coll Ue. assert (K:7<=k) by (clear - Kz;lia). assert (N4:4<=n) by (clear - Kz Z1;unfold k,level in Kz;lia).
 pose proof (lin3w23_marker.last_marker k K P64) as Lq. fold q in Lq.
 pose proof (lin3xs6_z_w60_step.switch_room n z Kz) as Rm. cbv zeta in Rm. fold k q in Rm.
 pose proof (lin3w60_step.uS_four n z Kz) as U4. unfold lin3w60_step.uS in U4. fold k q in U4.
 exists (lin3i08_pass.startMeter (S n) (Fb1R (S n))),lin3f27_link.FE,(lin3w59_read.qeSw n),(20+4*q).
 split.
 - unfold lin3xs6_z_xi2_step.lastPassB. cbv zeta. intros U c Site. fold k q. pose proof Site as (_ & Test & Sel). fold k q in Test,Sel. rewrite Stop in Test,Sel. cbn [lin3e787_site.selected] in Sel.
   exact (lin3xs6_z_xg0_pass.switch_rear n _ c K4 K Stop Band U4 Ue Lq Rm Coll Test Sel).
 - pose proof (lin3ex4_pass.sweep_le n N4) as Sw. fold k in Sw. pose proof (lin3w60_step.uS_uT n z Kz) as Eu. unfold lin3w60_step.uS in Eu. fold k q in Eu.
   unfold lin3ex4_pass.sizeP. cbv zeta. fold k q. change (turnsLeft (S n) (20+4*q)) with (turnsLeft (S n) (20+4*lastTurn (level n))).
   replace (turnsLeft (S n) (20+4*lastTurn (level n))) with (lin3v08_fold.uT n) by (unfold lin3v08_fold.uT;f_equal;lia).
   assert (Eq:lin3w59_read.qeSw n=lin3e456_mar.sweep_size (S n)+5*PK k+15+turnsLeft (S n) (lin3e705_gate.tailPairs q)*(PK k+3)+(3+2*(q+2))) by reflexivity.
   rewrite Eq,Eu,Nat.mul_add_distr_r. generalize dependent (turnsLeft (S n) (lin3e705_gate.tailPairs q)*(PK k+3)). generalize dependent (lin3e456_mar.sweep_size (S n)). clearbody q.
   split;[discriminate|]. split;[lia|]. split;[lia|]. split;[lia|]. split;[lia|]. exact (lin3ex4_pass.cap_pinch n0 z K4 N4).
Qed.
