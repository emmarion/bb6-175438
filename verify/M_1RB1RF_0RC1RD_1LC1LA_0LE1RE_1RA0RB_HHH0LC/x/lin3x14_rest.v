From BusyCoq Require BB62 Individual62.
From L3 Require lin3e137_cnt lin3e221_loop lin3e223_place lin3e35_kap lin3e699_guard lin3e83_law lin3h05_origin lin3h92_meter lin3h94_tail lin3v19_floor lin3v23_chain lin3v23_low lin3v23_unpaid lin3w09_root lin3w10_size lin3x03_mid lin3x07_site lin3x08_plug lin3x08_ready lin3x11_rest lin3x14_line lin3x14_root lin3x14_turn.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e659_bound.wideMarker lin3e573_order.valueAt lin3e678_scale.dropScale lin3e227_upper.tollL.
From L3 Require Import lin3e221_loop lin3e223_place.
Local Open Scope nat_scope.
Local Opaque lin3e671_law.rootDate.
Local Open Scope nat_scope.
Local Opaque lin3e669_align.rootLen lin3e594_prefix.passGaps.
From L3 Require Import lin3e699_guard.
Local Open Scope nat_scope.
Local Opaque lin3e696_room.lastRoom lastTurn lin3e716_iter.rearAfter lin3e716_seed.rootSeed.
From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require Import lin3e221_loop.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e35_kap lin3e223_place.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque upperP.
From L3 Require Import lin3e699_guard.
Local Open Scope nat_scope.
Local Opaque lastTurn lin3e787_visit.lastRear lin3e712_rest.previousGaps.
Local Open Scope nat_scope.
Local Opaque lin3e786_switch.secondToll lin3e787_pair.pairSite lin3e787_shift.beforeShift.
From L3 Require Import lin3e137_cnt lin3e223_place lin3e83_law lin3e35_kap.
Local Open Scope nat_scope.
Local Transparent lin3e787_pair.pairSite lin3e787_shift.beforeShift.
Local Opaque lin3f01_enter.trainRuns lin3f01_enter.olderRuns lin3f01_enter.trailIndex lin3f01_trail.tailAt lin3f01_trail.headFits.
From L3 Require Import lin3e137_cnt.
Local Open Scope nat_scope.
Local Notation lastTurnL := lin3h92_meter.lastTurnL.
Theorem root_part n m : 7<=level n -> level n<=16*m+43 -> lin3x07_site.rootDatesV n (4*m+14) ->
 (forall Q,Q<4*m+14 -> lin3h05_origin.roomAtO true n Q) -> lin3w09_root.rootPart n m (4*m+14) (lin3x03_mid.cutRow n m 2).
Proof.
 intros K HD RD Room. pose proof RD as (Lim & _).
 assert (E:lin3x03_mid.cutDate m 2=4*m+14) by (rewrite lin3x08_plug.date_two;clear;lia).
 rewrite <-E in Room,Lim,RD |- *.
 exact (lin3x08_plug.root_ready n m 2 ltac:(clear;lia) K HD Lim Room (lin3x08_ready.ready_ordinary n _ K RD)).
Qed.
Local Notation m25 := lin3x14_root.m25.
Local Notation QL := (lastTurnL (level 21)).
Local Notation u25 := (lin3h94_tail.turnsLeftO true (S 21) (S (S (S (S (lin3h05_origin.pairsO true QL)))))).
Lemma date25 : Z.of_nat QL=239831378496475%Z.
Proof. change (level 21) with 25. rewrite lin3x14_turn.last25. exact lin3x14_turn.q25_val. Qed.
Lemma turns25 : (119661896738240<=Z.of_nat u25<=119661896738266)%Z.
Proof.
 pose proof (lin3w10_size.cntO_bounds (S 21)) as C. pose proof (lin3x11_rest.pow_z (S 21+2)) as E.
 change (4^Z.of_nat (S 21+2))%Z with 281474976710656%Z in E. pose proof date25 as Q.
 assert (Cn:(2157974821448330<=Z.of_nat (lin3e137_cnt.cntA (S 21) true)<=2157974821448360)%Z).
 { revert C E. generalize (4^(S 21+2)) (lin3e137_cnt.cntA (S 21) true). clear. intros. lia. }
 pose proof (lin3x14_line.lift_turns 21) as Tb. cbv zeta in Tb.
 assert (Le:8*QL+50<=lin3e137_cnt.cntA (S 21) true) by (revert Q Cn;generalize QL (lin3e137_cnt.cntA (S 21) true);clear;intros;lia).
 specialize (Tb Le).
 revert Tb Q Cn. generalize QL (lin3e137_cnt.cntA (S 21) true) u25. clear. intros. lia.
Qed.
Theorem sizes25 : lin3x14_line.sizesLift 21 18 (4*m25+14).
Proof.
 unfold lin3x14_line.sizesLift. pose proof turns25 as U. pose proof date25 as Q. pose proof lin3x14_root.m25_val as M.
 pose proof lin3x14_turn.scale25 as P. change (lin3e83_law.pK 25) with (Z.of_nat (P0K (level 21))) in P.
 pose proof (lin3x11_rest.pow_z (5+18)) as F. change (4^Z.of_nat (5+18))%Z with 70368744177664%Z in F.
 revert U Q M P F. generalize u25 QL m25 (P0K (level 21)) (4^(5+18)). clear. intros. lia.
Qed.
Definition exit24 (dst:Q*tape) : Prop :=
 let k:=level 20 in let q:=lin3e699_guard.lastTurn k in let P:=upperP k in
 lin3v23_chain.childOutR lin3v23_unpaid.lowaU lin3v23_unpaid.lowbU 20 17 (19+4*q) (2*P+6) (2*PK k+4) (lin3v19_floor.resOf 20) dst /\
 lin3v23_low.handOKR lin3v23_unpaid.lowaU lin3v23_unpaid.lowbU 20 17 (19+4*q) (2*P+6) (2*PK k+4).
