From BusyCoq Require Individual62 TM.
From L3 Require lin3xv3_num lin3xv3_cross lin3xu9_two lin3xu9_lift lin3e774_residue lin3f14_gap lin3f15_child lin3v20_price lin3v20_tail4 lin3e105_skel lin3e51_wakef lin3e20_zone lin3e134_tok lin3e37_lean lin3v09_head lin3x75_room lin3b2_rle lin3e137_cnt lin3e13_turn lin3e20_asc lin3e221_loop lin3e222_child lin3e222_pair lin3e223_cycle lin3e223_place lin3e223_token lin3e224_class lin3e224_rear lin3e227_relay lin3e308_test lin3e35_kap lin3e368_origin lin3e36_res lin3e36_resK lin3e787_after lin3e787_first lin3e787_stop lin3e83_law lin3e92_inv lin3e93_sweep lin3e96_ind lin3f01_enter lin3h05_origin lin3h07_shift lin3h94_tail lin3i39_tail lin3k_phi lin3r_round lin3r_rules lin3w_wipe.
From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require Import lin3e221_loop.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3k_phi lin3b2_rle lin3e13_turn lin3e20_asc.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e35_kap lin3e223_place.
Import ListNotations.
From L3 Require Import lin3e227_relay lin3e93_sweep.
From L3 Require Import lin3e93_sweep lin3h05_origin lin3h07_shift lin3e223_cycle lin3e222_pair lin3e787_stop lin3e787_first lin3e787_after lin3e221_loop lin3e223_place lin3e223_token lin3e224_rear lin3e227_relay lin3e222_child lin3h94_tail lin3f01_enter lin3e137_cnt lin3e35_kap lin3e83_law lin3e224_class lin3e308_test lin3e92_inv lin3e36_res lin3e36_resK lin3e96_ind lin3e368_origin.
From L3 Require Import lin3e221_place lin3e92_crossz lin3xv3_num.
(* lin3ya9_site (stage lin3ya9, by hand): CROSSFOUR FROM THE SHIFT ON, FOR ANY ORIGIN of the pairs (o = true is the line).
   four_slot  : from lin3i39_tail.beforeShiftO to the slot behind the closed crossing: the shorter child's word in `produced`, then the older rows with a payable gap.  Every CrossFour law starts here.
   four_dropsO: the site law of the cascade band, 19208 Y <= 4091 * 2^pK, 2^pK <= 5 Y, Y = Yq at the index six on (lin3xv3_site.four_drops with the origin and the rear free).
   No register, no level cap, no number width. *)
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e525_bridge.freeAt upperP freeAtO.
Local Notation prepared o n Q := (first_dateO o (level n)<=Q /\ 2*pairsO o (S Q)<=cntA (S n) o /\ 2*pairsO o Q+12<=cntA (S n) o /\ fitsK (level n) (pairBase (level n) o (pairsO o Q)+10)).
Theorem four_slot o n Fb Q Rr c :
 let ka:=level n in let k:=pairsO o Q in
 let j:=nextEight (indexO o Q+8) in let d:=twoExtra (S (S (countO o Q))) in
 let h:=S (S (S k)) in let a:=trailIndexO ka o h in
 7<=ka -> prepared o n Q -> stopSpec ka j d CrossFour -> lin3i39_tail.beforeShiftO o n Fb Q (den Rr 0inf) c ->
 exists cr mid,c -[tm]->+ mid /\ lin3f15_child.rearPrice ka cr /\ lin3e105_skel.rN (N.of_nat cr-lin3e51_wakef.bneed (2*PK ka+3))=3 /\
  slot n o h (S (S d)) (Placed (produced ka j d)) (Lres (S n) Fb) (den (lin3f01_enter.olderRuns ka cr Rr) 0inf) mid /\
  largeExp ka j d /\ i0K ka+4<=firstIndex o h /\ 4<=a /\ firstIndex o h=i0K ka+a /\ i0K ka+(a-2)=j+4 /\ a<=pairBase ka o k+10 /\ lin3xv3_num.gapSizeR ka (produced ka j d).
Proof.
 intros ka k j d h a K7 (L & Count & Room2 & F) Test Bf. change (first_dateO o ka<=Q) in L. pose proof Bf as (Gt & _). destruct Bf as (A & s & x & Bs & a0 & R0 & C & G & Ge & Gap & ->).
 fold ka in A,C.
 assert (K:3<=ka) by lia.
 assert (Og:origin o<=1) by (destruct o;cbn [origin];lia).
 destruct (next_date o Q) as (Nk & Ni & Nt).
 pose proof (index_line o Q) as Id.
 assert (H0:i0K ka+4<=firstIndex o k).
 { pose proof L as L'. apply correct_dateO in L'. unfold firstIndex,k,pairsO,i0K.
   pose proof (Nat.Div0.mul_div_le ka 2). lia. }
 rewrite Nk in Count. fold k in Count.
 pose proof Test as (En & Pay2 & Three & Bad).
 rewrite <- (lin3e13_turn.rs_tl0_rep (N.to_nat (a0-2)) _) in Gap.
 assert (Ej:nextEight (indexO o Q+8)=firstIndex o k).
 { unfold relayIndex in Id. unfold nextEight,k. lia. }
 destruct (place_first n o k _ (indexO o Q+8) (S (S (countO o Q))) (Lres (S n) Fb) (den R0 0inf)
    s x (repeat Tp (S (N.to_nat (a0-2)))) Bs _
    H0 ltac:(unfold nextEight in Ej;lia) Count F (le_n _) A En C eq_refl G Gap) as (Bound & mid & Move & Placed).
 fold ka j d in Bound,Placed,Move.
 set (w:=lowerGap ka j d (bigToken s x)) in *.
 destruct (run_after_first n o k _ d w (Lres (S n) Fb) (den Rr 0inf) mid CrossFour ltac:(fold ka;lia) Count F (le_n _)
   ltac:(fold ka;rewrite <-Ej;exact Test) ltac:(fold ka;rewrite <-Ej;exact En) Bound Placed) as (mid2 & Move2 & After).
 cbv beta iota zeta delta [afterFirst] in After. fold ka in After. rewrite <-Ej in After. fold j w in After.
 destruct After as (Funded & After).
 assert (Lg:largeExp ka j d).
 { pose proof L as L'. apply correct_dateO in L'. unfold largeExp,j,d,nextEight,twoExtra,indexO,countO. lia. }
 destruct (lin3v20_price.rear_priceG ka _ _ j d s x K7 Gt C (lin3v20_price.spec_gates ka j d K7 Lg Test)) as (RP & RN).
 cbv zeta in RP,RN. fold w in RP,RN.
 set (cr:=cycleRear ka j d w) in *.
 rewrite <-lin3f01_enter.older_runs in After.
 assert (Facts:i0K ka+4<=firstIndex o h /\ 4<=a /\ firstIndex o h=i0K ka+a /\
   i0K ka+(a-2)=j+4 /\ a<=pairBase ka o k+10).
 { pose proof L as L'. apply correct_dateO in L'. unfold a,trailIndexO,pairBase,h,firstIndex,k,pairsO,j,nextEight,indexO,i0K in *.
   pose proof (Nat.Div0.mul_div_le ka 2). lia. }
 destruct (lin3f14_gap.cycle_band ka j d K Pay2 Three) as ((G1 & G2) & G3).
 assert (Gs:gapSizeR ka (produced ka j d)).
 { pose proof (lin3xu9_lift.upper_square ka K) as Uq. unfold lin3e774_residue.scale in Uq. rewrite <-!lin3e93_sweep.p4_eq in Uq. unfold gapSizeR. split;[|exact G3]. split;[exact G1|]. lia. }
 exists cr,mid2. split;[|split;[exact RP|split;[exact RN|split;[exact After|split;[exact Lg|]]]]].
 - refine (progress_evstep_trans _ _ _ _ _ Move2).
   unfold Walk,freeLeftO. fold ka. rewrite (proj2 (Nat.ltb_ge _ _) L).
   unfold lin3w_wipe.CHr in Move.
   pose proof (lin3r_round.rs_repP (S (N.to_nat (a0-2))) [] (den R0 0inf)) as U.
   rewrite app_nil_r in U. rewrite U in Move.
   replace (N.to_nat a0) with (S (S (N.to_nat (a0-2)))) by lia.
   replace (S (S (S (S (countO o Q))))) with (twoExtra (S (S (countO o Q)))) by (unfold twoExtra;lia).
   exact Move.
 - destruct Facts as (F1 & F2 & F3 & F4 & F5). repeat (split;[assumption|]). exact Gs.
Qed.
Theorem four_dropsO o n Fb Q Rr c :
 let ka:=level n in let k:=pairsO o Q in
 let j:=nextEight (indexO o Q+8) in let d:=twoExtra (S (S (countO o Q))) in
 let h:=S (S (S (S k))) in let a:=trailIndexO ka o h in let t:=S (S d) in
 7<=ka -> prepared o n Q -> stopSpec ka j d CrossFour ->
 (19208*Yq ka (j+6) (2+t)<=4091*2^pK ka)%Z -> (2^pK ka<=5*Yq ka (j+6) (2+t))%Z -> lin3i39_tail.beforeShiftO o n Fb Q (den Rr 0inf) c ->
 exists vs g p rest Rt cr dst,c -[tm]->+ dst /\
  dropsRearR ka vs g p rest Rt (lin3f01_enter.olderRuns ka cr Rr) /\
  lin3f15_child.rearPrice ka cr /\ lin3e105_skel.rN (N.of_nat cr-lin3e51_wakef.bneed (2*PK ka+3))=3 /\
  4<=a /\ firstIndex o h=i0K ka+a /\ 2*h+4<=cntA (S n) o /\ i0K ka+(a-2)=j+6 /\ expOK (i0K ka+(a-2)) (2+t) /\ (capK ka<=tokJ ka (i0K ka+(a-2)) (t+1))%Z /\
  tailAtO o n (Lres (S n) Fb) h a t (lin3e37_lean.L6K ka) (lin3e20_zone.trailRuns (vs++[g]) Rt) dst.
Proof.
 intros ka k j d h a t K7 Pr Test Bd1 Bd2 Bs.
 destruct (four_slot o n Fb Q Rr c K7 Pr Test Bs) as (cr & mid & Run1 & RP & RN & Sl & Lg & I1 & A1 & X1 & E1 & Fn & Gs).
 fold ka k j d in RP,RN,Sl,Lg,I1,A1,X1,E1,Fn,Gs. set (h0:=S (S (S k))) in *. set (a1:=trailIndexO ka o h0) in *.
 destruct Pr as (_ & _ & Room2 & F). fold ka k in F. fold k in Room2.
 assert (K:3<=ka) by lia. pose proof (four_valid _ _ _ Lg) as V. unfold largeExp in Lg.
 assert (Ej2:i0K ka+(a-2)=j+6).
 { clear - E1 I1 A1 X1. unfold a,a1,h,trailIndexO,pairBase,firstIndex,h0 in *. lia. }
 assert (Fn1:a1+1<=pairBase ka o k+10) by (clear - I1;unfold a1,trailIndexO,pairBase,h0,firstIndex in *;lia).
 assert (Mp:(0<2^pK ka)%Z) by (apply Z.pow_pos_nonneg;unfold pK;lia).
 assert (N:2*h+4<=cntA (S n) o) by (unfold h;clear - Room2;lia).
 assert (Ex2:expOK (j+6) (2+t)) by (unfold expOK,t;lia).
 assert (V1:valOKh ka (i0K ka+(a1-2)) (t+1)) by (rewrite E1;unfold t;replace (S (S d)+1) with (2+S d) by lia;apply V;lia).
 assert (V2:valOKh ka (j+6) (t+2)) by (unfold t;replace (S (S d)+2) with (2+S (S d)) by lia;apply V;lia).
 pose proof (lin3e134_tok.Yq_j1 ka K (j+6) (S (2+d)) ltac:(lia) ltac:(unfold lin3e134_tok.expZ;lia)) as B1.
 assert (Cp:(capK ka<=tokJ ka (j+6) (t+1))%Z).
 { unfold t in *. replace (S (S d)+1) with (S (2+d)) by lia. apply (proj2 (lin3e134_tok.cross_Y ka K (j+6) (S (2+d)) ltac:(lia) ltac:(unfold lin3e134_tok.expZ;lia))).
   replace (2+S (S d)) with (S (S (2+d))) in Bd1,Bd2 by lia. lia. }
 rewrite <-Ej2 in V2,Ex2,Bd1,Bd2,Cp.
 destruct (lin3xv3_cross.cross_tail o n Fb h0 t _ (lin3f01_enter.olderRuns ka cr Rr) mid (pairBase ka o k+10) I1 F Fn1 ltac:(unfold t,d,twoExtra;lia) N V1 V2 Ex2 Bd1 Bd2 Cp Gs Sl)
  as (vs & g & p & rest & Rt & dst & Run & _ & Rear & A4 & X & At).
 exists vs. exists g. exists p. exists rest. exists Rt. exists cr. exists dst. split;[exact (progress_trans _ _ _ _ Run1 Run)|]. split;[exact Rear|]. split;[exact RP|]. split;[exact RN|]. split;[exact A4|]. split;[exact X|]. split;[exact N|]. split;[exact Ej2|]. split;[exact Ex2|]. split;[exact Cp|exact At].
Qed.
