From BusyCoq Require Individual62 TM.
From L3 Require lin3b2_rle lin3e108_l1s lin3e136_foldv lin3e137_cnt lin3e13_turn lin3e20_asc lin3e220_choice lin3e221_loop lin3e221_place lin3e223_place lin3e223_token lin3e224_class lin3e227_relay lin3e308_test lin3e326_convert lin3e326_tokens lin3e35_kap lin3e368_origin lin3e36_res lin3e36_resK lin3e37_lean lin3e731_render lin3e787_after lin3e787_first lin3e787_stop lin3e83_law lin3e92_inv lin3e96_ind lin3f01_enter lin3f15_child lin3f16_price lin3h05_origin lin3h07_shift lin3h94_tail lin3i39_tail lin3r_round lin3r_rules lin3v04_gain lin3v08_bill lin3v20_series4 lin3w_wipe lin3x28_fsite lin3x38_tser.
From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require Import lin3e221_loop.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3b2_rle lin3e13_turn lin3e20_asc.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e35_kap lin3e223_place.
Import ListNotations.
From L3 Require Import lin3e227_relay.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e525_bridge.freeAt upperP.
From L3 Require Import lin3h05_origin lin3h07_shift lin3e221_place lin3e787_stop lin3e787_first lin3e787_after lin3e221_loop lin3e223_place lin3e223_token lin3e227_relay lin3h94_tail lin3f01_enter lin3e108_l1s lin3e137_cnt lin3e326_tokens lin3e35_kap lin3e83_law lin3e224_class lin3e308_test lin3e92_inv lin3e36_res lin3e36_resK lin3e96_ind lin3e368_origin lin3e326_convert lin3e37_lean lin3e220_choice.
Local Opaque upperP.
Local Opaque freeAtO.
From L3 Require lin3xt6_gap lin3xt6_lser lin3x38_tsite lin3x75_room lin3v21_three lin3v09_head lin3e93_sweep.
Local Notation returned_trailO := lin3x38_tsite.returned_trailO.
(* lin3xt6_lsite: lin3x38_tsite.tail_threeO (CrossThree, either origin, from the shift to the finished trail) with the exact room of CrossThree's OWN closing gap (lin3xt6_gap.room_any) for the full or slack head. *)
Theorem tail_threeL o n Fb Q (Rr:list run) c :
 let ka:=level n in let k:=pairsO o Q in
 let j:=nextEight (indexO o Q+8) in let d:=twoExtra (S (S (countO o Q))) in
 let h:=S (S k) in let a:=trailIndexO ka o h in let i:=i0K ka+(a-2) in
 first_dateO o ka<=Q -> 2*pairsO o (S Q)<=cntA (S n) o -> 2*k+12<=cntA (S n) o ->
 fitsK ka (pairBase ka o k+10) ->
 7<=ka -> stopSpec ka j d CrossThree -> lin3x28_fsite.fullBandO n o Q ->
 lin3i39_tail.beforeShiftO o n Fb Q (den Rr 0inf) c ->
 exists g cr Rt dst,c -[tm]->+ dst /\
  (L6K ka<=g)%N /\ den Rt 0inf=lin3e136_foldv.itemV (lin3e731_render.Bword (PK ka) cr) (den Rr 0inf) /\
  tailAtO o n (Lres (S n) Fb) h a (S d) g Rt dst /\ lin3x28_fsite.fullPrice ka g cr /\
  lin3v09_head.exactRoom ka i (S d) g /\ (lin3e93_sweep.p4 (P0K ka)<=Z.of_N (lin3v21_three.leanGap ka i (S d) g))%Z /\
  g=N.of_nat (countM ka (j+2) (2+S d)+3).
Proof.
 intros ka k j d h a i L Count Room2 F K7 Test Band (A & s & x & Bs & a0 & R0 & C & G & Ge & Gap & ->).
 fold ka in A,C.
 assert (K:3<=ka) by (unfold ka,level;lia).
 assert (Og:origin o<=1) by (destruct o;cbn [origin];lia).
 destruct (next_date o Q) as (Nk & Ni & Nt).
 pose proof (index_line o Q) as Id.
 assert (H0:i0K ka+4<=firstIndex o k).
 { pose proof L as L'. apply correct_dateO in L'. unfold firstIndex,k,pairsO,i0K.
   pose proof (Nat.Div0.mul_div_le ka 2). lia. }
 rewrite Nk in Count. fold k in Count.
 pose proof Test as (One & (Two & _) & _).
 rewrite <- (lin3e13_turn.rs_tl0_rep (N.to_nat (a0-2)) _) in Gap.
 assert (Ej:nextEight (indexO o Q+8)=firstIndex o k).
 { unfold relayIndex in Id. unfold nextEight,k. lia. }
 destruct (place_first n o k _ (indexO o Q+8) (S (S (countO o Q))) (Lres (S n) Fb) (den R0 0inf)
    s x (repeat Tp (S (N.to_nat (a0-2)))) Bs _
    H0 ltac:(unfold nextEight in Ej;lia) Count F (le_n _) A One C eq_refl G Gap) as (Bound & mid & Move & Placed).
 fold ka j d in Bound,Placed,Move.
 set (w:=lowerGap ka j d (bigToken s x)) in *.
 destruct (run_after_first n o k _ d w (Lres (S n) Fb) (den Rr 0inf) mid CrossThree ltac:(fold ka;lia) Count F (le_n _)
   ltac:(fold ka;rewrite <-Ej;exact Test) ltac:(fold ka;rewrite <-Ej;exact One) Bound Placed) as (mid2 & Move2 & After).
 cbv beta iota zeta delta [afterFirst] in After. fold ka in After. rewrite <-Ej in After. fold j w in After.
 destruct After as (_ & After). rewrite <-lin3f01_enter.older_runs in After.
 destruct (lin3xt6_lser.facts_threeL o n Q L Room2 Test) as ((A4 & X & Ex & P2) & V2).
 cbv zeta in A4,X,Ex,P2,V2. fold ka k j d in A4,X,Ex,P2,V2. fold h in A4,X,Ex,P2. fold a in A4,X,Ex,P2. fold i in Ex,P2.
 assert (Facts:i=j+2 /\ a<=pairBase ka o k+10 /\ i0K ka+4<=firstIndex o h).
 { pose proof L as L'. apply correct_dateO in L'. unfold i,a,trailIndexO,pairBase,h,firstIndex,k,pairsO,j,nextEight,indexO,i0K in *.
   pose proof (Nat.Div0.mul_div_le ka 2). lia. }
 destruct Facts as (Ei & Ea & I1).
 assert (N:2*h+4<=cntA (S n) o) by (unfold h;lia).
 assert (V1:valOKh ka i (S d+1)).
 { rewrite Ei. replace (S d+1) with (2+d) by lia.
   assert (Lg:largeExp ka j d).
   { pose proof L as L'. apply correct_dateO in L'. unfold largeExp,j,d,nextEight,twoExtra,indexO,countO. lia. }
   apply (four_valid _ _ _ Lg). lia. }
 destruct (returned_trailO o n h (S d) _ (Lres (S n) Fb) _ mid2 (pairBase ka o k+10) I1 F Ea ltac:(lia) V1 After) as (Pay & Start).
 fold ka a in Pay,Start.
 assert (Rm:lin3v09_head.exactRoom ka i (S d) (N.of_nat (countM ka i (2+S d)+3)) /\
   (lin3e93_sweep.p4 (P0K ka)<=Z.of_N (lin3v21_three.leanGap ka i (S d) (N.of_nat (countM ka i (2+S d)+3))))%Z).
 { refine (lin3xt6_gap.room_any ka i (S d) K7 ltac:(clear;lia) Ex _ P2 _);rewrite Ei;[exact V2|exact (proj2 Two)]. }
 match type of Pay with (_ <= ?g0)%N => assert (Rg:lin3v09_head.exactRoom ka i (S d) g0 /\ (lin3e93_sweep.p4 (P0K ka)<=Z.of_N (lin3v21_three.leanGap ka i (S d) g0))%Z)
   by (rewrite Ei;rewrite Ei in Rm;exact Rm) end.
 destruct (lin3x75_room.finish_crossO_room o n (Lres (S n) Fb) h a (S d) _ _ mid2 A4 ltac:(lia) X N Ex P2 (proj1 Rg) Pay Start)
   as (dst & Run & End).
 destruct (lin3f16_price.carried_token ka _ _ s x K A C) as ((T1 & T2) & T3).
 destruct (lin3v08_bill.full_price ka j d (bigToken s x) K (conj T1 T2) T3 One Two V2 Band) as (Bc & Cr & Res).
 destruct (lin3v04_gain.gain_res ka (j+2) (S d) K V2 (proj2 Two)) as (G3 & _ & GU).
 eexists. exists (N.of_nat (residueM ka (j+2) (2+S d) w)). eexists. exists dst.
 split.
 { refine (progress_evstep_trans _ _ _ _ (progress_evstep_trans _ _ _ _ _ Move2) Run).
   unfold Walk,freeLeftO. fold ka. rewrite (proj2 (Nat.ltb_ge _ _) L).
   unfold lin3w_wipe.CHr in Move.
   pose proof (lin3r_round.rs_repP (S (N.to_nat (a0-2))) [] (den R0 0inf)) as U.
   rewrite app_nil_r in U. rewrite U in Move.
   replace (N.to_nat a0) with (S (S (N.to_nat (a0-2)))) by lia.
   replace (S (S (S (S (countO o Q))))) with (twoExtra (S (S (countO o Q)))) by (unfold twoExtra;lia).
   exact Move. }
 split;[exact Pay|]. split;[exact (lin3f15_child.older_item ka _ Rr)|]. split;[exact End|].
 split;[exact (conj G3 (conj (GU Band) (conj Bc (conj Cr Res))))|]. split;[exact (proj1 Rg)|split;[exact (proj2 Rg)|reflexivity]].
Qed.
