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
(* lin3xu9_site: FROM THE CONTACT TO THE TRAIL, stop MergeTwo with ANY dropped marker count: 352 X < 15 A and no upper band (X = 4^PK; MergeTwo itself gives 15 A <= 480 X, `cross_room`), for BOTH origins of the pairs.
   drop_tail: from the merge's arrival; tail_drop_line: from the line's shift; tail_drop_pair / site_drop: from the pair site of the three other routes (any rear).
   Proof text after lin3xu4_site (drop_tail ..), with the visit lin3xu9_lift.base_drops in place of base_mergeW. *)
From L3 Require lin3xu9_lift lin3xu9_route lin3v04_band lin3e134_tok.
Lemma room_numbers (a u z A:Z) : (1024<=a -> 0<=u<=a -> 0<=z ->
 3*A=7680*(a*a*a*(5*z+2))+384*(a*a*(5*z+2))-16*(a*(5*z+2))-96*a-256*u-4*z-60 -> 5*(5*z+2)<a -> 15*A<=480*(16*(a*a*a*a)))%Z.
Proof.
 intros Ha Hu Hz HA H. set (Y:=(5*z+2)%Z) in *.
 assert (P2:(0<a*a)%Z) by nia. assert (P3:(0<a*a*a)%Z) by (apply Z.mul_pos_pos;lia).
 assert (H1:(a*a*a*(5*Y+1)<=a*a*a*a)%Z) by (apply Z.mul_le_mono_nonneg_l;lia).
 assert (H2:(a*a*(5*Y)<=a*a*a)%Z) by (apply Z.mul_le_mono_nonneg_l;lia).
 assert (H3:(0<=a*Y)%Z) by (apply Z.mul_nonneg_nonneg;lia).
 replace (a*a*a*(5*Y+1))%Z with (5*(a*a*a*Y)+a*a*a)%Z in H1 by ring.
 replace (a*a*(5*Y))%Z with (5*(a*a*Y))%Z in H2 by ring.
 set (q3:=(a*a*a*Y)%Z) in *. set (q2:=(a*a*Y)%Z) in *. set (q1:=(a*Y)%Z) in *. set (d4:=(a*a*a*a)%Z) in *. set (d3:=(a*a*a)%Z) in *. clearbody q3 q2 q1 d4 d3. lia.
Qed.
(* a merge that is still enabled has room for the whole descent *)
Theorem cross_room ka i t : 3<=ka -> expOK i (2+t) -> lin3e221_blocks.enables ka i t -> (15*lin3e701_range.deficit ka i (2+t)<=480*4^Z.of_nat (PK ka))%Z.
Proof.
 intros K E (_ & C).
 destruct (lin3v04_band.deficit_Y ka i (2+t) K ltac:(lia) E) as (z & Z0 & U & H3 & ->).
 apply (lin3e134_tok.cross_Y ka K i (2+t) ltac:(lia) E) in C. rewrite Z0 in C.
 exact (room_numbers _ _ z _ (proj1 (lin3e134_tok.A_big ka K)) (lin3e134_tok.u_le ka K) U H3 ltac:(lia)).
Qed.
Definition dropBandO n o Q :=
 let ka:=level n in let j:=nextEight (indexO o Q+8) in let d:=twoExtra (S (S (countO o Q))) in
 (352*4^Z.of_nat (PK ka)<15*lin3e701_range.deficit ka (j+2) (2+S d))%Z.
Theorem drop_tail o n Fb Q (Rr:list run) s x :
 let ka:=level n in let k:=pairsO o Q in
 let j:=nextEight (indexO o Q+8) in let d:=twoExtra (S (S (countO o Q))) in
 let h:=S (S k) in let a:=trailIndexO ka o h in
 let w:=lowerGap ka j d (bigToken s x) in
 first_dateO o ka<=Q -> 2*k+12<=cntA (S n) o -> fitsK ka (pairBase ka o k+10) ->
 stopSpec ka j d MergeTwo -> dropBandO n o Q ->
 lin3e224_rear.carryData ka (indexO o Q+8) (S (S (countO o Q))) s x -> lin3e223_cycle.gates ka (indexO o Q+8) (S (S (countO o Q))) -> (2*p4 (upperP ka)<=Z.of_nat w)%Z ->
 lin3e448_cross.arrival_data ka (j+2) (S d) ->
 exists v vs g p rest Rt dst,lin3e448_cross.before_merge ka (j+2) (S d) w (restAt ka o (cntA (S n) o) (S (S k)) (Lres (S n) Fb)) (den Rr 0inf) -[tm]->+ dst /\
  (L6K ka<=v)%N /\ lin3e707_token.broad ka v /\
  lin3xu9_route.dropsRear ka vs g p rest Rt Rr /\
  tailAtO o n (Lres (S n) Fb) h a (S d) v (lin3e20_zone.trailRuns (vs++[g]) Rt) dst.
Proof.
 intros ka k j d h a w L Room2 F Test Band C A Bound Data.
 assert (K:3<=ka) by (unfold ka,level;lia).
 assert (Og:origin o<=1) by (destruct o;cbn [origin];lia).
 pose proof (index_line o Q) as Id.
 pose proof Test as (One & Two & NoPay).
 destruct (lin3xh4_ser.series_shortO2 o n Q (L6K ka) L Room2 Two NoPay (N.le_refl _))
  as ((_ & _ & _ & Ei) & (A4 & X & Ex & P2) & (V2 & V1 & Cap)).
 cbv zeta in Ei,A4,X,Ex,P2,V2,V1,Cap. fold ka k j d in Ei,A4,X,Ex,P2,V2,V1,Cap. fold h in Ei,A4,X,Ex,P2. fold a in Ei,A4,X,Ex,P2.
 assert (Ea:a<=pairBase ka o k+10).
 { pose proof L as L'. apply correct_dateO in L'. unfold a,trailIndexO,pairBase,h,firstIndex,k,pairsO,i0K in *.
   pose proof (Nat.Div0.mul_div_le ka 2). lia. }
 set (left:=restAt ka o (cntA (S n) o) (S (S k)) (Lres (S n) Fb)) in *.
 destruct (lin3f16_price.carried_token ka _ _ s x K A C) as ((T1 & T2) & T3).
 pose proof (lin3f16_price.enabled_rem ka j d K One) as X0. cbv zeta in X0.
 pose proof (lin3e38_sz.regP ka K) as R.
 pose proof (lin3e38_sz.L_A _ R) as EL. pose proof (lin3e38_sz.n_A _ R) as NA. pose proof (lin3e38_sz.A_big _ R) as AB.
 pose proof (lin3xu9_lift.upper_square ka K) as Up. unfold lin3e774_residue.scale in Up.
 assert (Gs:lin3xu9_lift.gapSize ka w).
 { unfold lin3xu9_lift.gapSize. split;[split;[exact Bound|]|].
   - unfold w,lowerGap. unfold w,lowerGap in Bound. set (Av:=(4^Z.of_nat (PK ka))%Z) in *.
     assert (AX:(Av<=Av*Av)%Z) by (rewrite <-(Z.mul_1_l Av) at 1;apply Z.mul_le_mono_nonneg_r;lia). lia.
   - assert (Ew:(Z.of_nat w=Z.of_N (bigToken s x)-2+(1-8*Z.of_N (LpN (PK ka))+3*Z.of_nat (PK ka)+lin3e92_inv.remT ka j (2+d))*4)%Z).
     { pose proof (p4_eq (upperP ka)) as Yp. pose proof (Z.pow_pos_nonneg 4 (Z.of_nat (upperP ka)) ltac:(lia) ltac:(lia)) as Yq0. unfold w,lowerGap. unfold w,lowerGap in Bound. lia. }
     rewrite Ew,Z.mod_add by lia. exact T3. }
 pose proof (cross_room ka (j+2) (S d) K ltac:(rewrite <-Ei;exact Ex) Two) as Hi.
 destruct (lin3xu9_lift.base_drops ka (j+2) (S d) K V2 Data (conj Band Hi) left w Rr Gs)
   as (jj & J1 & v & vs & g & p & rest & Rt & Bs & Lv & Pay & Bv & Rear & HB & Gap & Path).
 pose proof (lin3e704_hidden.hidden_trail ka (pairBase ka o k+10) a (S d) v (lin3e20_zone.trailRuns (vs++[g]) Rt)
    left Bs (g+2)%N Rt K F ltac:(lia) ltac:(lia)) as Start.
 cbv zeta in Start. rewrite Ei in Start.
 specialize (Start V1 Cap HB ltac:(clear;lia) ltac:(replace (g+2-2)%N with g by (clear;lia);exact Gap)).
 assert (N:2*h+4<=cntA (S n) o) by (unfold h;lia).
 assert (Pos:(0<2^pK ka)%Z) by (apply Z.pow_pos_nonneg;unfold pK;lia).
 assert (Price:(2^pK ka<=1280*Yq ka (i0K ka+(a-2)) (2+S d))%Z) by lia.
 assert (Fits:headFitsO o n h (S d)).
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
   exact (lin3e705_price.count_room ka i (S d) _ _ v0 B D ltac:(lia) Ex Al P2). }
 destruct (finish_crossO o n (Lres (S n) Fb) h a (S d) v _ _ A4 ltac:(lia) X N Ex Price Fits Pay Start)
   as (dst & Run & End).
 exists v. exists vs. exists g. exists p. exists rest. exists Rt. exists dst. split;[exact (progress_evstep_trans _ _ _ _ Path Run)|].
 split;[exact Pay|]. split;[exact Bv|]. split;[exact Rear|exact End].
Qed.
Theorem tail_drop_line o n Fb Q (Rr:list run) c :
 let ka:=level n in let k:=pairsO o Q in
 let j:=nextEight (indexO o Q+8) in let d:=twoExtra (S (S (countO o Q))) in
 let h:=S (S k) in let a:=trailIndexO ka o h in
 first_dateO o ka<=Q -> 2*pairsO o (S Q)<=cntA (S n) o -> 2*k+12<=cntA (S n) o ->
 fitsK ka (pairBase ka o k+10) ->
 stopSpec ka j d MergeTwo -> dropBandO n o Q ->
 lin3i39_tail.beforeShiftO o n Fb Q (den Rr 0inf) c ->
 exists v vs g p rest Rt dst,c -[tm]->+ dst /\
  (L6K ka<=v)%N /\ lin3e707_token.broad ka v /\
  lin3xu9_route.dropsRear ka vs g p rest Rt Rr /\
  tailAtO o n (Lres (S n) Fb) h a (S d) v (lin3e20_zone.trailRuns (vs++[g]) Rt) dst.
Proof.
 intros ka k j d h a L Count Room2 F Test Band (A & s & x & Bs & a0 & R0 & C & G & Ge & Gap & ->).
 fold ka in A,C.
 assert (K:3<=ka) by (unfold ka,level;lia).
 assert (Og:origin o<=1) by (destruct o;cbn [origin];lia).
 destruct (next_date o Q) as (Nk & Ni & Nt).
 pose proof (index_line o Q) as Id.
 assert (H0:i0K ka+4<=firstIndex o k).
 { pose proof L as L'. apply correct_dateO in L'. unfold firstIndex,k,pairsO,i0K.
   pose proof (Nat.Div0.mul_div_le ka 2). lia. }
 rewrite Nk in Count. fold k in Count.
 pose proof Test as (One & Two & NoPay).
 rewrite <- (lin3e13_turn.rs_tl0_rep (N.to_nat (a0-2)) _) in Gap.
 assert (Ej:nextEight (indexO o Q+8)=firstIndex o k).
 { unfold relayIndex in Id. unfold nextEight,k. lia. }
 destruct (place_first n o k _ (indexO o Q+8) (S (S (countO o Q))) (Lres (S n) Fb) (den R0 0inf)
    s x (repeat Tp (S (N.to_nat (a0-2)))) Bs _
    H0 ltac:(unfold nextEight in Ej;lia) Count F (le_n _) A One C eq_refl G Gap) as (Bound & mid & Move & Placed).
 fold ka j d in Bound,Placed,Move.
 set (w:=lowerGap ka j d (bigToken s x)) in *.
 destruct (run_after_first n o k _ d w (Lres (S n) Fb) (den Rr 0inf) mid MergeTwo ltac:(fold ka;lia) Count F (le_n _)
   ltac:(fold ka;rewrite <-Ej;exact Test) ltac:(fold ka;rewrite <-Ej;exact One) Bound Placed) as (mid2 & Move2 & After).
 cbv beta iota zeta delta [afterFirst] in After. fold ka in After. rewrite <-Ej in After. fold j w in After.
 destruct After as (Data & ->).
 destruct (drop_tail o n Fb Q Rr s x L Room2 F Test Band C A Bound Data) as (v & vs & g & p & rest & Rt & dst & Path & Q0).
 exists v. exists vs. exists g. exists p. exists rest. exists Rt. exists dst. split;[|exact Q0].
 { refine (progress_trans _ _ _ _ (progress_evstep_trans _ _ _ _ _ Move2) Path).
   unfold Walk,freeLeftO. fold ka. rewrite (proj2 (Nat.ltb_ge _ _) L).
   unfold lin3w_wipe.CHr in Move.
   pose proof (lin3r_round.rs_repP (S (N.to_nat (a0-2))) [] (den R0 0inf)) as U.
   rewrite app_nil_r in U. rewrite U in Move.
   replace (N.to_nat a0) with (S (S (N.to_nat (a0-2)))) by lia.
   replace (S (S (S (S (countO o Q))))) with (twoExtra (S (S (countO o Q)))) by (unfold twoExtra;lia).
   exact Move. }
Qed.
(* the same from the pair site of the pinch, the fold and the child; r = the older markers and the rear behind them *)
Theorem tail_drop_pair n q rear c :
 let ka:=level n in let k:=18+4*q in let j:=firstIndex false k in let d:=3+2*(q+2) in
 let h:=S (S k) in let a:=trailIndexO ka false h in
 7<=ka -> q=lin3e699_guard.lastTurn ka -> stopSpec ka (20+8*(q+2)) (3+2*(q+2)) MergeTwo ->
 (352*4^Z.of_nat (PK ka)<15*lin3e701_range.deficit ka (j+2) (2+S d))%Z ->
 lin3e787_pair.pairSite n q rear MergeTwo c ->
 exists v vs g p rest Rt dst,c -[tm]->+ dst /\
  (L6K ka<=v)%N /\ lin3e707_token.broad ka v /\
  lin3xu9_route.dropsRear ka vs g p rest Rt (lin3e20_zone.trailRuns (lin3e712_rest.previousGaps ka q) rear) /\
  tailAtO false n (Lres (S n) (lin3e91_chain.Fb1R (S n))) h a (S d) v (lin3e20_zone.trailRuns (vs++[g]) Rt) dst.
Proof.
 intros ka k j d h a K7 Eq Test Band (A & s & x & C & Bound & After). fold ka in A,C,Bound,After.
 pose proof (lin3e700_space.room_to_cross n K7) as Room. fold ka in Room. rewrite <-Eq in Room.
 pose proof (lin3f01_site.last_room n K7) as Cnt. fold ka in Cnt. rewrite <-Eq in Cnt.
 destruct (lin3f01_site.turn_facts n q Room) as (K & J & _ & _ & F & _). fold ka in K,J,F.
 pose proof (proj1 Room) as L. fold ka in L.
 cbv beta iota zeta delta [afterFirst] in After. fold ka in After. destruct After as (Data & ->).
 assert (Ej:nextEight (indexO false q+8)=j) by (unfold nextEight,indexO,j,k,firstIndex;cbn [origin];lia).
 assert (Ed:twoExtra (S (S (countO false q)))=d) by (unfold twoExtra,countO,d;cbn [origin];lia).
 assert (Ej2:20+8*(q+2)=j) by (unfold j,k,firstIndex;cbn [origin];lia).
 fold d in Test. rewrite Ej2 in Test.
 pose proof (drop_tail false n (lin3e91_chain.Fb1R (S n)) q (lin3e20_zone.trailRuns (lin3e712_rest.previousGaps ka q) rear) s x) as W.
 cbv zeta in W. unfold dropBandO in W. cbv zeta in W. fold ka in W. rewrite Ej,Ed in W.
 exact (W ltac:(exact L) Cnt F Test Band C A Bound Data).
Qed.
Theorem site_drop n rear c :
 let ka:=level n in let q:=lin3e699_guard.lastTurn ka in let k:=18+4*q in let j:=firstIndex false k in let d:=3+2*(q+2) in
 let h:=S (S k) in let a:=trailIndexO ka false h in
 7<=ka -> chooseStop ka q=MergeTwo ->
 (352*4^Z.of_nat (PK ka)<15*lin3e701_range.deficit ka (j+2) (2+S d))%Z ->
 lin3xs4_stop.siteR n rear c ->
 exists v vs g p rest Rt dst,c -[tm]->+ dst /\
  (L6K ka<=v)%N /\ lin3e707_token.broad ka v /\
  lin3xu9_route.dropsRear ka vs g p rest Rt (lin3e20_zone.trailRuns (lin3e712_rest.previousGaps ka q) rear) /\
  tailAtO false n (Lres (S n) (lin3e91_chain.Fb1R (S n))) h a (S d) v (lin3e20_zone.trailRuns (vs++[g]) Rt) dst.
Proof.
 intros ka q k j d h a K7 Stop Band (Test & Site). fold ka q in Test,Site. rewrite Stop in Test,Site.
 exact (tail_drop_pair n q rear c K7 eq_refl Test Band Site).
Qed.
