(* lin3xj2_tail: from the shift to the trail for CrossFour, with the EXACT room of the closing gap in place of the head-fits test (lin3v20_tail4.tail_fourO, last call lin3x75_room.finish_crossO_room). *)
From BusyCoq Require Individual62 TM.
From L3 Require lin3v09_head lin3x75_room lin3b2_rle lin3e137_cnt lin3e13_turn lin3e20_asc lin3e221_loop lin3e222_child lin3e222_pair lin3e223_cycle lin3e223_place lin3e223_token lin3e224_class lin3e224_rear lin3e227_relay lin3e308_test lin3e35_kap lin3e368_origin lin3e36_res lin3e36_resK lin3e787_after lin3e787_first lin3e787_stop lin3e83_law lin3e92_inv lin3e93_sweep lin3e96_ind lin3f01_enter lin3h05_origin lin3h07_shift lin3h94_tail lin3i39_tail lin3k_phi lin3r_round lin3r_rules lin3w_wipe.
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
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e525_bridge.freeAt upperP.
From L3 Require Import lin3e93_sweep lin3h05_origin lin3h07_shift lin3e223_cycle lin3e222_pair lin3e787_stop lin3e787_first lin3e787_after lin3e221_loop lin3e223_place lin3e223_token lin3e224_rear lin3e227_relay lin3e222_child lin3h94_tail lin3f01_enter lin3e137_cnt lin3e35_kap lin3e83_law lin3e224_class lin3e308_test lin3e92_inv lin3e36_res lin3e36_resK lin3e96_ind lin3e368_origin.
Local Opaque upperP.
Local Opaque freeAtO.
Theorem tail_leanO o n Fb Q Rr c :
 let ka:=level n in let k:=pairsO o Q in
 let j:=nextEight (indexO o Q+8) in let d:=twoExtra (S (S (countO o Q))) in
 let h:=S (S (S k)) in let a:=trailIndexO ka o h in
 first_dateO o ka<=Q -> 2*pairsO o (S Q)<=cntA (S n) o -> 2*k+12<=cntA (S n) o ->
 fitsK ka (pairBase ka o k+10) ->
 stopSpec ka j d CrossFour -> lin3v09_head.exactRoom ka (i0K ka+(a-2)) (S (S d)) (N.of_nat (6*Lp (PK ka))) ->
 lin3i39_tail.beforeShiftO o n Fb Q (den Rr 0inf) c ->
 exists s m dst,c -[tm]->+ dst /\
  carryData ka (indexO o Q+8) (S (S (countO o Q))) s m /\
  let w:=lowerGap ka j d (bigToken s m) in let cr:=cycleRear ka j d w in
  (p4 (upperP ka)<=2*Z.of_nat (afterChild ka cr))%Z /\
  tailAtO o n (Lres (S n) Fb) h a (S (S d)) (N.of_nat (6*Lp (PK ka)))
    (trainRuns (PK ka) (produced ka j d) (lin3f01_enter.olderRuns ka cr Rr)) dst.
Proof.
 intros ka k j d h a L Count Room2 F Test Guard (A & s & x & Bs & a0 & R0 & C & G & Ge & Gap & ->).
 fold ka in A,C.
 assert (K:3<=ka) by (unfold ka,level;lia).
 assert (Og:origin o<=1) by (destruct o;cbn [origin];lia).
 destruct (next_date o Q) as (Nk & Ni & Nt).
 pose proof (index_line o Q) as Id.
 assert (H0:i0K ka+4<=firstIndex o k).
 { pose proof L as L'. apply correct_dateO in L'. unfold firstIndex,k,pairsO,i0K.
   pose proof (Nat.Div0.mul_div_le ka 2). lia. }
 rewrite Nk in Count. fold k in Count.
 pose proof Test as (En & _ & _ & Bad).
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
 set (cr:=cycleRear ka j d w) in *.
 rewrite <-lin3f01_enter.older_runs in After.
 assert (Facts:i0K ka+4<=firstIndex o h /\ 4<=a /\ firstIndex o h=i0K ka+a /\
   i0K ka+(a-2)=j+4 /\ a<=pairBase ka o k+10).
 { pose proof L as L'. apply correct_dateO in L'. unfold a,trailIndexO,pairBase,h,firstIndex,k,pairsO,j,nextEight,indexO,i0K in *.
   pose proof (Nat.Div0.mul_div_le ka 2). lia. }
 destruct Facts as (I1 & A4 & X & Ei & Ea).
 assert (Lg:largeExp ka j d).
 { pose proof L as L'. apply correct_dateO in L'. unfold largeExp,j,d,nextEight,twoExtra,indexO,countO. lia. }
 pose proof (four_valid _ _ _ Lg) as V.
 set (i:=i0K ka+(a-2)) in *.
 assert (V1:valOKh ka i (S (S d)+1)).
 { rewrite Ei. replace (S (S d)+1) with (2+S d) by lia. apply V. lia. }
 destruct (placed_trailO o n h (S (S d)) _ (Lres (S n) Fb) _ mid2 (pairBase ka o k+10) I1 F Ea ltac:(lia) V1 After) as (Pay & Start).
 fold ka a in Pay,Start.
 assert (Ex:expOK i (2+S (S d))) by (rewrite Ei;unfold largeExp in Lg;unfold expOK;lia).
 assert (Price:(2^pK ka<=1280*Yq ka i (2+S (S d)))%Z).
 { apply (cross_fail ka i (S (S d)) K);[|exact Ex|].
   - replace (i+2) with (j+6) by lia. apply V. lia.
   - replace (i+2) with (j+6) by lia. exact Bad. }
 destruct (lin3x75_room.finish_crossO_room o n (Lres (S n) Fb) h a (S (S d)) _ _ mid2 A4 ltac:(lia) X ltac:(unfold h;lia) Ex Price Guard Pay Start)
   as (dst & Run & End).
 exists s,x,dst. split.
 - refine (progress_evstep_trans _ _ _ _ (progress_evstep_trans _ _ _ _ _ Move2) Run).
   unfold Walk,freeLeftO. fold ka. rewrite (proj2 (Nat.ltb_ge _ _) L).
   unfold lin3w_wipe.CHr in Move.
   pose proof (lin3r_round.rs_repP (S (N.to_nat (a0-2))) [] (den R0 0inf)) as U.
   rewrite app_nil_r in U. rewrite U in Move.
   replace (N.to_nat a0) with (S (S (N.to_nat (a0-2)))) by lia.
   replace (S (S (S (S (countO o Q))))) with (twoExtra (S (S (countO o Q)))) by (unfold twoExtra;lia).
   exact Move.
 - split;[exact C|]. cbv zeta. split;[exact Funded|exact End].
Qed.
