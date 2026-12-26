From BusyCoq Require BB62 Helper Individual62 TM.
From L3 Require lin3b1_jump lin3b2_rle lin3e105_skel lin3e126_foldz lin3e137_cnt lin3e13_turn lin3e20_asc lin3e221_loop lin3e223_place lin3e223_token lin3e227_relay lin3e326_tokens lin3e35_kap lin3e368_origin lin3e36_res lin3e36_resK lin3e37_lean lin3e38_sz lin3e701_range lin3e705_price lin3e774_residue lin3e787_after lin3e787_first lin3e787_stop lin3e83_law lin3e92_crossz lin3e92_inv lin3e93_sweep lin3e96_ind lin3f01_tight lin3f16_price lin3h05_origin lin3h07_shift lin3h94_tail lin3i39_tail lin3m2_ahalf lin3r_round lin3r_rules lin3v07_mpass lin3v08_short lin3v08_site lin3v08_word lin3w_wipe lin3x07_sser.
From L3 Require lin3e704_hidden lin3e707_token lin3e9_ret lin3v07_zero lin3xh4_merge lin3xh4_ser.
From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require Import lin3e221_loop.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3b1_jump lin3b2_rle lin3m2_ahalf lin3e13_turn lin3e20_asc.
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
From L3 Require Import lin3e93_sweep lin3h05_origin lin3h07_shift lin3e787_stop lin3e787_first lin3e787_after lin3e221_loop lin3e223_place lin3e223_token lin3e227_relay lin3h94_tail lin3e137_cnt lin3e326_tokens lin3e35_kap lin3e83_law lin3e92_inv lin3e92_crossz lin3e36_res lin3e36_resK lin3e96_ind lin3e368_origin lin3e37_lean lin3f01_tight.
Local Opaque upperP.
Local Opaque freeAtO.
From L3 Require lin3xh4_ssite lin3e787_pair lin3f01_site lin3e787_shift lin3e700_space lin3xs4_stop lin3e224_rear lin3e223_cycle lin3e448_cross lin3e699_guard lin3e712_rest lin3e91_chain lin3e707_token.
From L3 Require lin3xu9_lift lin3xu9_route lin3v04_band lin3e134_tok.
From L3 Require lin3xg3_ser lin3x07_fser lin3w59_price lin3f15_child lin3f01_enter lin3e222_pair lin3e700_cross lin3ya5_price lin3ya5_lift lin3e51_wakef lin3w59_tail lin3v20_tail4 lin3e308_test lin3e223_token lin3e712_rest lin3e134_tok.
From L3 Require Import lin3e700_cross lin3e221_blocks lin3e223_cycle.
Local Notation produced := lin3e222_pair.produced.
Local Notation dropsRearB := lin3ya5_lift.dropsRearB.
Local Notation sideBand := lin3ya5_lift.sideBand.
Local Notation olderRuns := lin3f01_enter.olderRuns.
(* lin3ya5_site: THE SITE LAW OF MergeFour WITH THE SHORTER CHILD, any origin of the pairs, any rear, any number of dropped markers (0 or 1 here).
   From the fourth arrival to the trail: hidden token v, markers vs, a gap g, the shorter child's word paid from side b, then the OLDER frozen word with a payable gap G0, then the rear.
   quad_tail : from the arrival of pair four;  quad_line : from the line's shift;  quad_pair : from the pair site of pinch, fold and child.
   The twin of lin3xu9_site at pair four; the trail and its series are those of lin3x07_fser.series_liftO (h = k + 4, t = S (S d)).  No margin / rOK. *)
Definition quadBandO b n o Q : Prop :=
 let ka:=level n in let j:=nextEight (indexO o Q+8) in let d:=twoExtra (S (S (countO o Q))) in
 sideBand b (4^Z.of_nat (PK ka)) (lin3e701_range.deficit ka (j+6) (2+S (S d))).
(* what the site leaves: tail_rest = everything the reading asks *)
Definition quadTail o n Fb b h a t (O:list run) c : Prop := let ka:=level n in
 exists v vs g p rest G0 Rt dst,c -[tm]->+ dst /\ (L6K ka<=v)%N /\ lin3e707_token.broad ka v /\
  dropsRearB ka b vs g p rest Rt (olderRuns ka G0 O) /\ lin3f15_child.rearPrice ka G0 /\ lin3e105_skel.rN (N.of_nat G0-lin3e51_wakef.bneed (2*PK ka+3))=3 /\
  tailAtO o n (Lres (S n) Fb) h a t v (lin3e20_zone.trailRuns (vs++[g]) Rt) dst.
Theorem quad_tail o n Fb b Q (Rr:list run) :
 let ka:=level n in let k:=pairsO o Q in
 let j:=nextEight (indexO o Q+8) in let d:=twoExtra (S (S (countO o Q))) in
 let h:=S (S (S (S k))) in let a:=trailIndexO ka o h in
 first_dateO o ka<=Q -> 2*k+12<=cntA (S n) o -> fitsK ka (pairBase ka o k+10) ->
 stopSpec ka j d MergeFour -> quadBandO b n o Q -> lin3e448_cross.arrival_data ka (j+6) (S (S d)) ->
 exists v vs g p rest Rt dst,lin3e448_cross.before_merge ka (j+6) (S (S d)) (produced ka j d) (restAt ka o (cntA (S n) o) h (Lres (S n) Fb)) (den Rr 0inf) -[tm]->+ dst /\
  (L6K ka<=v)%N /\ lin3e707_token.broad ka v /\ dropsRearB ka b vs g p rest Rt Rr /\
  tailAtO o n (Lres (S n) Fb) h a (S (S d)) v (lin3e20_zone.trailRuns (vs++[g]) Rt) dst.
Proof.
 intros ka k j d h a L Room2 F Test Band Data.
 assert (K:3<=ka) by (unfold ka,level;lia).
 assert (Og:origin o<=1) by (destruct o;cbn [origin];lia).
 pose proof (index_line o Q) as Id.
 pose proof Test as (_ & M2 & E4 & En & NoPay).
 pose proof (lin3v20_tail4.large_line o n Q L) as Lg. fold ka j d in Lg.
 pose proof (lin3e308_test.four_valid _ _ _ Lg) as V0.
 assert (V2:valOKh ka (j+6) (2+S (S d))) by (apply V0;clear;lia).
 destruct (lin3x07_fser.series_liftO o n Q (L6K ka) L Room2 En NoPay V2 (N.le_refl _))
  as ((_ & _ & _ & Ei) & (A4 & X & Ex & P2)).
 cbv zeta in Ei,A4,X,Ex,P2. fold ka k j d in Ei,A4,X,Ex,P2. fold h in Ei,A4,X,Ex,P2. fold a in Ei,A4,X,Ex,P2.
 assert (Ea:a<=pairBase ka o k+10).
 { pose proof L as L'. apply correct_dateO in L'. unfold a,trailIndexO,pairBase,h,firstIndex,k,pairsO,i0K in *.
   pose proof (Nat.Div0.mul_div_le ka 2). lia. }
 set (left:=restAt ka o (cntA (S n) o) h (Lres (S n) Fb)) in *.
 destruct (lin3ya5_lift.base_dropsB ka b (j+6) (S (S d)) K V2 Data Band left (produced ka j d) Rr (lin3ya5_lift.produced_gap ka j d K M2 E4))
   as (jj & J1 & v & vs & g & p & rest & Rt & Bs & Lv & Pay & Bv & Rear & HB & Gap & Path).
 assert (Lg':8<=j) by (unfold j,nextEight;clear;lia).
 assert (V1:valOKh ka (j+6) (S (S d)+1)).
 { pose proof (V0 (j+4) (S d) ltac:(clear;lia)) as V4. pose proof (lin3e92_inv.valOKh_exp ka ltac:(clear - K;lia) _ _ V2) as E2. replace (S (S d)+1) with (2+S d) by (clear;lia). unfold valOKh in V4|-*. lia. }
 assert (Cap:(capK ka<=tokJ ka (j+6) (S (S d)+1))%Z).
 { assert (E2:(0<=lin3e134_tok.expZ (j+6) (2+S (S d)))%Z) by (rewrite Ei in Ex;unfold lin3e134_tok.expZ,expOK in *;lia).
   pose proof (proj1 (lin3e134_tok.cross_Y ka K (j+6) (2+S (S d)) ltac:(lia) E2) (proj2 En)) as Y2.
   pose proof (lin3e134_tok.Yq_j1 ka K (j+6) (2+S d) ltac:(lia) ltac:(rewrite Ei in Ex;unfold lin3e134_tok.expZ,expOK in *;lia)) as Y1.
   replace (S (S d)+1) with (2+S d) by (clear;lia).
   apply (proj2 (lin3e134_tok.cross_Y ka K (j+6) (2+S d) ltac:(lia) ltac:(rewrite Ei in Ex;unfold lin3e134_tok.expZ,expOK in *;lia))).
   replace (S (2+S d)) with (2+S (S d)) in Y1 by (clear;lia).
   pose proof (lin3e92_inv.Yq_pos ka K (j+6) (2+S (S d)) ltac:(lia) ltac:(rewrite <-Ei;exact Ex)). lia. }
 pose proof (lin3e704_hidden.hidden_trail ka (pairBase ka o k+10) a (S (S d)) v (lin3e20_zone.trailRuns (vs++[g]) Rt)
    left Bs (g+2)%N Rt K F ltac:(lia) ltac:(lia)) as Start.
 cbv zeta in Start. rewrite Ei in Start.
 specialize (Start V1 Cap HB ltac:(clear;lia) ltac:(replace (g+2-2)%N with g by (clear;lia);exact Gap)).
 assert (N:2*h+4<=cntA (S n) o) by (unfold h;lia).
 assert (Pos:(0<2^pK ka)%Z) by (apply Z.pow_pos_nonneg;unfold pK;lia).
 assert (Price:(2^pK ka<=1280*Yq ka (i0K ka+(a-2)) (2+S (S d)))%Z) by lia.
 assert (Fits:headFitsO o n h (S (S d))).
 { unfold headFitsO. fold ka.
   set (m:=S n) in *. set (u:=turnsLeftO o m h) in *.
   assert (M:m+3=ka) by (unfold m,ka,level;lia).
   destruct (turns_specO o m h N) as (U & Lc). fold u in U,Lc.
   set (i:=i0K ka+(a-2)) in *.
   assert (Z0:cntA m o+origin o=i0K ka+a+2*u+leftCountO o m) by (unfold firstIndex in X;lia).
   pose proof (align_lastO o m i u ltac:(unfold i;lia)) as Al. rewrite M in Al.
   destruct (seed_casesO o m) as (B & D). rewrite M in D.
   destruct u as [|v0];[lia|]. replace (S v0-1) with v0 by lia.
   apply slack_room. unfold firstCount.
   exact (lin3e705_price.count_room ka i (S (S d)) _ _ v0 B D ltac:(lia) Ex Al P2). }
 destruct (finish_crossO o n (Lres (S n) Fb) h a (S (S d)) v _ _ A4 ltac:(lia) X N Ex Price Fits Pay Start)
   as (dst & Run & End).
 exists v. exists vs. exists g. exists p. exists rest. exists Rt. exists dst. split;[exact (progress_evstep_trans _ _ _ _ Path Run)|].
 split;[exact Pay|]. split;[exact Bv|]. split;[exact Rear|exact End].
Qed.
Theorem quad_line o n Fb b Q (Rr:list run) c :
 let ka:=level n in let k:=pairsO o Q in
 let j:=nextEight (indexO o Q+8) in let d:=twoExtra (S (S (countO o Q))) in
 let h:=S (S (S (S k))) in let a:=trailIndexO ka o h in
 first_dateO o ka<=Q -> 2*k+12<=cntA (S n) o ->
 fitsK ka (pairBase ka o k+10) ->
 stopSpec ka j d MergeFour -> quadBandO b n o Q ->
 lin3i39_tail.beforeShiftO o n Fb Q (den Rr 0inf) c -> quadTail o n Fb b h a (S (S d)) Rr c.
Proof.
 intros ka k j d h a L Room2 F Test Band (A & s & x & Bs & a0 & R0 & C & G & Ge & Gap & ->).
 fold ka in A,C.
 assert (K:3<=ka) by (unfold ka,level;lia).
 assert (Og:origin o<=1) by (destruct o;cbn [origin];lia).
 destruct (next_date o Q) as (Nk & Ni & Nt).
 pose proof (index_line o Q) as Id.
 assert (H0:i0K ka+4<=firstIndex o k).
 { pose proof L as L'. apply correct_dateO in L'. unfold firstIndex,k,pairsO,i0K.
   pose proof (Nat.Div0.mul_div_le ka 2). lia. }
 pose proof Test as (One & M2 & E4 & En & NoPay). pose proof (proj1 One) as One'.
 assert (Count:2*fourMore k<=cntA (S n) o) by (unfold fourMore;lia).
 rewrite <- (lin3e13_turn.rs_tl0_rep (N.to_nat (a0-2)) _) in Gap.
 assert (Ej:nextEight (indexO o Q+8)=firstIndex o k).
 { unfold relayIndex in Id. unfold nextEight,k. lia. }
 destruct (place_first n o k _ (indexO o Q+8) (S (S (countO o Q))) (Lres (S n) Fb) (den R0 0inf)
    s x (repeat Tp (S (N.to_nat (a0-2)))) Bs _
    H0 ltac:(unfold nextEight in Ej;lia) Count F (le_n _) A One' C eq_refl G Gap) as (Bound & mid & Move & Placed).
 fold ka j d in Bound,Placed,Move.
 set (w:=lowerGap ka j d (bigToken s x)) in *.
 destruct (run_after_first n o k _ d w (Lres (S n) Fb) (den Rr 0inf) mid MergeFour ltac:(fold ka;lia) Count F (le_n _)
   ltac:(fold ka;rewrite <-Ej;exact Test) ltac:(fold ka;rewrite <-Ej;exact One') Bound Placed) as (mid2 & Move2 & After).
 cbv beta iota zeta delta [afterFirst fourthArrival] in After. fold ka in After. rewrite <-Ej in After. fold j w in After.
 destruct After as (_ & Data & ->).
 set (g0:=cycleRear ka j d w) in *.
 destruct (quad_tail o n Fb b Q (olderRuns ka g0 Rr) L Room2 F Test Band Data) as (v & vs & g & p & rest & Rt & dst & Path & Pay & Bv & Rear & End).
 destruct (lin3w59_price.rear_price_base ka (indexO o Q+8) (S (S (countO o Q))) s x K A C (conj One (conj M2 E4))) as (RP & RN).
 exists v. exists vs. exists g. exists p. exists rest. exists g0. exists Rt. exists dst. split.
 { refine (progress_trans _ _ _ _ (progress_evstep_trans _ _ _ _ _ Move2) _).
   - unfold Walk,freeLeftO. fold ka. rewrite (proj2 (Nat.ltb_ge _ _) L).
     unfold lin3w_wipe.CHr in Move.
     pose proof (lin3r_round.rs_repP (S (N.to_nat (a0-2))) [] (den R0 0inf)) as U.
     rewrite app_nil_r in U. rewrite U in Move.
     replace (N.to_nat a0) with (S (S (N.to_nat (a0-2)))) by lia.
     replace (S (S (S (S (countO o Q))))) with (twoExtra (S (S (countO o Q)))) by (unfold twoExtra;lia).
     exact Move.
   - rewrite (lin3f01_enter.older_runs ka g0 Rr) in Path. exact Path. }
 split;[exact Pay|]. split;[exact Bv|]. split;[exact Rear|]. split;[exact RP|]. split;[exact RN|exact End].
Qed.
Theorem quad_pair n b q rear c :
 let ka:=level n in let k:=18+4*q in let j:=firstIndex false k in let d:=3+2*(q+2) in
 let h:=S (S (S (S k))) in let a:=trailIndexO ka false h in
 7<=ka -> q=lin3e699_guard.lastTurn ka -> stopSpec ka (20+8*(q+2)) (3+2*(q+2)) MergeFour ->
 sideBand b (4^Z.of_nat (PK ka)) (lin3e701_range.deficit ka (j+6) (2+S (S d))) ->
 lin3e787_pair.pairSite n q rear MergeFour c ->
 quadTail false n (lin3e91_chain.Fb1R (S n)) b h a (S (S d)) (lin3e20_zone.trailRuns (lin3e712_rest.previousGaps ka q) rear) c.
Proof.
 intros ka k j d h a K7 Eq Test Band (A & s & x & C & Bound & After). fold ka in A,C,Bound,After.
 pose proof (lin3e700_space.room_to_cross n K7) as Room. fold ka in Room. rewrite <-Eq in Room.
 pose proof (lin3f01_site.last_room n K7) as Cnt. fold ka in Cnt. rewrite <-Eq in Cnt.
 destruct (lin3f01_site.turn_facts n q Room) as (K & J & _ & _ & F & _). fold ka in K,J,F.
 pose proof (proj1 Room) as L. fold ka in L.
 cbv beta iota zeta delta [afterFirst fourthArrival] in After. fold ka in After. destruct After as (_ & Data & ->).
 assert (Ej:nextEight (indexO false q+8)=j) by (unfold nextEight,indexO,j,k,firstIndex;cbn [origin];lia).
 assert (Ed:twoExtra (S (S (countO false q)))=d) by (unfold twoExtra,countO,d;cbn [origin];lia).
 assert (Ej2:20+8*(q+2)=j) by (unfold j,k,firstIndex;cbn [origin];lia).
 destruct (lin3w59_price.rear_price_four ka q s x K A C Test) as (RP & RN). cbv zeta in RP,RN. fold k in RP,RN. fold j d in RP,RN.
 fold d in Test. rewrite Ej2 in Test.
 set (g0:=cycleRear ka j d (lowerGap ka j d (bigToken s x))) in *.
 pose proof (quad_tail false n (lin3e91_chain.Fb1R (S n)) b q (olderRuns ka g0 (lin3e20_zone.trailRuns (lin3e712_rest.previousGaps ka q) rear))) as W.
 cbv zeta in W. unfold quadBandO in W. cbv zeta in W. fold ka in W. rewrite Ej,Ed in W.
 destruct (W ltac:(exact L) Cnt F Test Band Data) as (v & vs & g & p & rest & Rt & dst & Path & Pay & Bv & Rear & End).
 exists v. exists vs. exists g. exists p. exists rest. exists g0. exists Rt. exists dst. rewrite (lin3f01_enter.older_runs ka g0 _) in Path.
 split;[exact Path|]. split;[exact Pay|]. split;[exact Bv|]. split;[exact Rear|]. split;[exact RP|]. split;[exact RN|exact End].
Qed.
