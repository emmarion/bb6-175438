From BusyCoq Require Individual62.
From L3 Require lin3b2_rle lin3e20_zone lin3e221_loop lin3e233_train lin3e292_choose lin3e292_end lin3e35_kap lin3e366_train lin3e41_tow lin3e476_entries lin3e56_memo lin3e584_plan lin3e584_row lin3e605_split lin3e626_kind lin3e687_row lin3e690_price lin3e714_train lin3e721_fund lin3e72_ind lin3e740_test lin3e740_train lin3e741_train lin3e742_level lin3e756_step lin3e757_bound lin3e769_width lin3e84_seq lin3e93_sweep lin3i08_kind lin3i18_cap lin3i22_rear lin3i48_level lin3v05_band.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b2_rle lin3e20_zone lin3e41_tow lin3e93_sweep.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e659_bound.wideMarker lin3e573_order.valueAt lin3e678_scale.dropScale lin3e227_upper.tollL.
From L3 Require Import lin3e221_loop lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e671_law.rootDate.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e669_align.rootLen lin3e594_prefix.passGaps.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e696_room.lastRoom lin3e699_guard.lastTurn lin3e716_iter.rearAfter lin3e716_seed.rootSeed.
From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require Import lin3e41_tow lin3e221_loop.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b2_rle lin3e20_zone.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e35_kap.
Import ListNotations.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e223_place.upperP.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e699_guard.lastTurn lin3e787_visit.lastRear lin3e712_rest.previousGaps.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e786_switch.secondToll lin3e787_pair.pairSite lin3e787_shift.beforeShift.
From L3 Require Import lin3e35_kap lin3e93_sweep.
Local Open Scope nat_scope.
Local Transparent lin3e787_pair.pairSite lin3e787_shift.beforeShift.
Local Opaque lin3f01_enter.trainRuns lin3f01_enter.olderRuns lin3f01_enter.trailIndex lin3f01_trail.tailAt lin3f01_trail.headFits.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Notation altitude := lin3e584_plan.altitude.
Local Notation dbAt := lin3e687_row.dbAt.
Local Notation profile := lin3e584_row.profile.
Local Notation affordable := lin3e690_price.affordable.
Local Notation PlainB := lin3e626_kind.PlainB.
Local Notation DeathTrain := lin3e626_kind.DeathTrain.
Local Notation FrozenV := lin3e626_kind.FrozenV.
Local Notation Swept := lin3e626_kind.Swept.
Local Notation nextKind := lin3e626_kind.nextKind.
Local Notation nextSize := lin3e626_kind.nextSize.
Definition Wk n z : lin3e756_step.sizes := fun t u => affordable (level n) z t u.
Definition jxOf n : Z := Z.of_nat (8*P0K (level (S n))+20).
Lemma limit_lin P a : a<=P -> 16*(a*P)<=lin3e714_train.limit P.
Proof.
 intro A. unfold lin3e714_train.limit. rewrite Nat.pow_2_r.
 pose proof (Nat.mul_le_mono_r _ _ P A). nia.
Qed.
Lemma tail_cases (t:bool) u r0 rho A q :
 2<=u -> r0<4 -> rho<4 ->
 let s:=nextKind (Swept t) r0 in let pp:=nextSize s (nextSize (Swept t) u A r0) q rho in
 (u+A+q<=pp+1 /\ pp<=u+A+q+3) /\
 (nextKind s rho=PlainB \/ nextKind s rho=DeathTrain \/ nextKind s rho=FrozenV).
Proof.
 intros U R0 Rh.
 assert (C0:r0=0 \/ r0=1 \/ r0=2 \/ r0=3) by (clear - R0;lia).
 assert (C1:rho=0 \/ rho=1 \/ rho=2 \/ rho=3) by (clear - Rh;lia).
 clear R0 Rh.
 destruct C0 as [->|[->|[->| ->]]];destruct C1 as [->|[->|[->| ->]]];destruct t;
  cbv beta iota zeta delta [lin3e626_kind.nextKind lin3e626_kind.nextSize Nat.eqb Nat.even negb lin3e605_split.farSize
   lin3e366_train.sizeD lin3e233_train.z3 lin3e292_choose.sizeAt lin3e292_choose.heightAt lin3e292_choose.widthAt
   lin3e292_end.extent];
  (split;[lia|first [left;reflexivity|right;left;reflexivity|right;right;reflexivity]]).
Qed.
Lemma tail_any (t:bool) u r0 rho A q :
 2<=u -> rho<4 ->
 let s:=nextKind (Swept t) r0 in let pp:=nextSize s (nextSize (Swept t) u A r0) q rho in
 (u+A+q<=pp+1 /\ pp<=u+A+q+3) /\
 (nextKind s rho=PlainB \/ nextKind s rho=DeathTrain \/ nextKind s rho=FrozenV).
Proof.
 intros U Rh.
 assert (X:exists r',r'<4 /\ nextKind (Swept t) r0=nextKind (Swept t) r' /\
   nextSize (Swept t) u A r0=nextSize (Swept t) u A r').
 { destruct r0 as [|[|n]];[exists 0|exists 1|exists 2];(split;[lia|]);destruct t;split;reflexivity. }
 destruct X as (r' & R4 & E1 & E2). cbv zeta. rewrite E1,E2. exact (tail_cases t u r' rho A q U R4 Rh).
Qed.
Lemma end_arith (T p0 F z q' u pp A1 D0 p1 az a2 d1 lim:nat) :
 368*F=3*p0+11 -> 1024*(2*p0+2)<=T -> z+7<=p0 ->
 A1+3*p0=2*T+z+2 -> D0+3*p0+2=T+z -> p1=4*p0+11 ->
 az+3*p1=2*(T+2*F)+z+1 -> a2+3*p1=2*(16*T+40+32*F)+S z+2 -> d1+3*p1+2=16*T+40+32*F+S z ->
 2*T<=q'<=16*T -> D0+19<=u -> u+4<=A1 ->
 u+A1+(4*T+8)<=pp<=u+A1+(4*T+8)+4 -> 16*(4*pp)<=lim ->
 let Cc:=4*T+8 in let Pc:=2*Cc+4 in let qf:=q'+5+3*T+9+Cc+3 in
 (128<=pp /\ pp+2<=Pc /\ 64<=qf /\ qf+pp+5<=lim) /\
 qf+16<=a2 /\ 66<=qf /\ Pc+8<=a2 /\ 8*p1+20+10<=Pc /\
 8*p1+20+10+16<=qf+pp+4 /\
 az+100<=qf /\ az+80<=qf+pp+4-17 /\ az+80<=qf+pp+2-17 /\
 d1+3<=qf+pp+4-17 /\ d1+3<=qf+pp+5-16 /\ qf+pp+5+5<=a2 /\
 S p1<=qf+pp+3 /\ d1+20<=qf+pp+2 /\ 4<=pp.
Proof. intros. cbv zeta. repeat split;lia. Qed.
Lemma end_facts n z q' u pp :
 let k:=level n in let T:=dP (profile k (S z)) in let Cc:=Pnx T in let Pc:=PEof Cc in
 let qf:=q'+5+3*T+9+Cc+3 in let A1:=altitude k (S z) in
 let p1:=P0K (S k) in let az:=altitude (S k) z in let a2:=altitude (S k) (S (S z)) in let d1:=dbAt (S k) (S z) in
 k=z+7 -> 2*T<=q'<=16*T -> dbAt k z+19<=u -> u+4<=A1 -> u+A1+Cc<=pp<=u+A1+Cc+4 ->
 (128<=pp /\ pp+2<=Pc /\ 64<=qf /\ qf+pp+5<=lin3e714_train.limit pp) /\
 qf+16<=a2 /\ 66<=qf /\ Pc+8<=a2 /\ 8*p1+20+10<=Pc /\
 8*p1+20+10+16<=qf+pp+4 /\
 az+100<=qf /\ az+80<=qf+pp+4-17 /\ az+80<=qf+pp+2-17 /\
 d1+3<=qf+pp+4-17 /\ d1+3<=qf+pp+5-16 /\ qf+pp+5+5<=a2 /\
 S p1<=qf+pp+3 /\ d1+20<=qf+pp+2 /\ 4<=pp.
Proof.
 intros k T Cc Pc qf A1 p1 az a2 d1 K Q Lo Hi Pw.
 destruct (lin3v05_band.top_facts k z K) as (HF & HT & _ & _ & Hz & _ & P1 & E0 & _ & E2). cbv zeta in HF,HT,E0,E2. fold T in HF,HT,E0,E2.
 pose proof (lin3v05_band.alt_closed k z) as HA. fold T A1 in HA.
 pose proof (lin3v05_band.db_closed k z) as HD. fold T in HD.
 pose proof (lin3v05_band.alt_here (S k) z) as Haz. rewrite E0 in Haz. fold az p1 in Haz.
 pose proof (lin3v05_band.alt_closed (S k) (S z)) as Ha2. rewrite E2 in Ha2. fold a2 p1 in Ha2.
 pose proof (lin3v05_band.db_closed (S k) (S z)) as Hd1. rewrite E2 in Hd1. fold d1 p1 in Hd1.
 fold p1 in P1.
 assert (P4:4<=pp) by (unfold Cc,Pnx in Pw;lia).
 pose proof (limit_lin pp 4 P4) as Lim.
 unfold Cc,Pnx in Pw.
 pose proof (end_arith T (P0K k) (4^(5+z)) z q' u pp A1 (dbAt k z) p1 az a2 d1 (lin3e714_train.limit pp)
   HF HT Hz HA HD P1 Haz Ha2 Hd1 Q Lo Hi Pw Lim) as R.
 cbv zeta in R. unfold qf,Pc,Cc,PEof,Pnx. exact R.
Qed.
Theorem ice_exp n : 3<=n -> lin3i22_rear.iceExp (S n) (jxOf n).
Proof.
 intro N. unfold lin3i22_rear.iceExp,jxOf.
 pose proof (lin3i18_cap.scale_rel (S n) ltac:(lia)) as S1.
 replace (S n+4) with (level (S n)) in S1 by (unfold level;lia).
 rewrite (lin3e84_seq.lp_S (S n)).
 replace (S (S (S n))+2) with (level (S n)) by (unfold level;lia).
 revert S1. generalize (lin3e56_memo.lp (lin3e72_ind.seqL (S n))),(P0K (level (S n))). intros a b S1. lia.
Qed.
Lemma paid_any n e : 3<=n -> 8*P0K (level (S n))+20+10+16<=e -> lin3e740_test.paidEnd (S n) e.
Proof.
 intros N H. unfold lin3e740_test.paidEnd. rewrite lin3e93_sweep.p4_eq.
 destruct (ice_exp n N) as (A & B & C).
 refine (Z.le_trans _ _ _ (lin3e742_level.credit_limit (S n) (jxOf n) A B C) _).
 unfold jxOf. clear - H. apply Z.pow_le_mono_r;lia.
Qed.
Theorem end_plain n z (R:list run) q' u pp :
 let k:=level n in let T:=dP (profile k (S z)) in let Cc:=Pnx T in let A1:=altitude k (S z) in
 k=z+7 -> 1<=z -> 2*T<=q'<=16*T -> dbAt k z+19<=u -> u+4<=A1 -> u+A1+Cc<=pp<=u+A1+Cc+4 ->
 lin3e626_kind.suffix PlainB pp=den R 0inf ->
 lin3i08_kind.endKind n (S z) false (Wk (S n) (S z)) R (PEof Cc) (q'+5+3*T+9+Cc+3).
Proof.
 intros k T Cc A1 K Z Q Lo Hi Pw Sf.
 destruct (end_facts n z q' u pp K Q Lo Hi Pw) as (Room & U & Q66 & PcA & PcL & E4 & A3q & F4 & F2 & D4 & D5 & H5 & P0 & Lw & _).
 fold k T Cc A1 in Room,U,Q66,PcA,PcL,E4,A3q,F4,F2,D4,D5,H5,P0,Lw.
 assert (N:3<=n) by (unfold k,level in K;lia).
 unfold lin3i08_kind.endKind. cbv zeta. change (level (S n)) with (S k).
 split;[exact U|]. exists pp. split;[exact Room|]. left. unfold lin3e741_train.bareEnd.
 split;[clear - N;lia|]. split;[exact (paid_any n _ N E4)|]. split.
 { apply (lin3e721_fund.reserve_depth (S n) true _ z);change (level (S n)) with (S k);
    [clear - K;lia|exact Z|clear - K;lia|]. rewrite <-lin3e476_entries.reserve_true. exact F4. }
 split;[exact Sf|]. split.
 { unfold lin3e769_width.sweepRoom,lin3e757_bound.ceiling. cbv zeta. change (level (S n)) with (S k).
   rewrite <-lin3e476_entries.reserve_true.
   split;[clear - K;lia|]. split;[exact D4|]. split;[clear - H5;lia|exact PcA]. }
 unfold Wk. change (level (S n)) with (S k). apply lin3v05_band.inner_closed. clear - Lw H5. lia.
Qed.
Theorem end_train n z (R:list run) q' u pp :
 let k:=level n in let T:=dP (profile k (S z)) in let Cc:=Pnx T in let A1:=altitude k (S z) in
 k=z+7 -> 1<=z -> 2*T<=q'<=16*T -> dbAt k z+19<=u -> u+4<=A1 -> u+A1+Cc<=pp<=u+A1+Cc+4 ->
 lin3e626_kind.suffix DeathTrain pp=den R 0inf ->
 lin3i08_kind.endKind n (S z) false (Wk (S n) (S z)) R (PEof Cc) (q'+5+3*T+9+Cc+3).
Proof.
 intros k T Cc A1 K Z Q Lo Hi Pw Sf.
 destruct (end_facts n z q' u pp K Q Lo Hi Pw) as (Room & U & Q66 & PcA & PcL & E4 & A3q & F4 & F2 & D4 & D5 & H5 & P0 & Lw & _).
 fold k T Cc A1 in Room,U,Q66,PcA,PcL,E4,A3q,F4,F2,D4,D5,H5,P0,Lw.
 assert (N:3<=n) by (unfold k,level in K;lia).
 unfold lin3i08_kind.endKind. cbv zeta. change (level (S n)) with (S k).
 split;[exact U|]. exists pp. split;[exact Room|]. right. exists z. unfold lin3e740_train.endSize.
 split;[clear - K;lia|]. split;[exact Z|]. split;[clear - K;lia|]. split;[exact A3q|].
 split;[apply (paid_any n _ N);change (level (S n)) with (S k);clear - E4;lia|]. split;[exact Sf|]. split.
 { unfold lin3e769_width.sweepRoom,lin3e757_bound.ceiling. cbv zeta. change (level (S n)) with (S k).
   rewrite <-lin3e476_entries.reserve_false.
   split;[clear - K;lia|]. split;[exact D5|]. split;[exact H5|exact PcA]. }
 unfold Wk. change (level (S n)) with (S k). apply lin3v05_band.inner_closed. clear - Lw H5. lia.
Qed.
Theorem end_ice n z q' u pp :
 let k:=level n in let T:=dP (profile k (S z)) in let Cc:=Pnx T in let A1:=altitude k (S z) in
 k=z+7 -> 1<=z -> 2*T<=q'<=16*T -> dbAt k z+19<=u -> u+4<=A1 -> u+A1+Cc<=pp<=u+A1+Cc+4 ->
 lin3i22_rear.iceArithG (S n) (jxOf n) (S z) false (PEof Cc) (q'+5+3*T+9+Cc+3) pp.
Proof.
 intros k T Cc A1 K Z Q Lo Hi Pw.
 destruct (end_facts n z q' u pp K Q Lo Hi Pw) as (Room & U & Q66 & PcA & PcL & E4 & A3q & F4 & F2 & D4 & D5 & H5 & P0 & Lw & _).
 fold k T Cc A1 in Room,U,Q66,PcA,PcL,E4,A3q,F4,F2,D4,D5,H5,P0,Lw.
 unfold lin3i22_rear.iceArithG. cbv zeta. change (level (S n)) with (S k).
 split;[reflexivity|]. split;[clear;lia|]. split;[clear - K;lia|]. split;[exact U|]. split;[exact Room|].
 split;[exact Q66|]. split;[unfold jxOf;change (level (S n)) with (S k);clear - PcL;lia|]. split;[exact PcA|].
 split;[clear - H5;lia|]. split;[exact P0|]. split.
 { replace (S k-8) with z by (clear - K;lia). exact F2. }
 apply lin3v05_band.inner_closed. clear - Lw H5. lia.
Qed.
Theorem cap_step n i : 3<=n -> Nat.odd (S n)=true -> lin3i48_level.capW n i.
Proof. intros N O. unfold lin3i48_level.capW. apply lin3i18_cap.start_cap_level;[lia|exact O]. Qed.
