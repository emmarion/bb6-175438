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
From L3 Require lin3xh4_ssite lin3xu4_merge lin3e787_pair lin3f01_site lin3e787_shift lin3e700_space lin3xs4_stop lin3e224_rear lin3e223_cycle lin3e448_cross lin3e699_guard lin3e712_rest lin3e91_chain lin3e707_token.
(* lin3xu4_site: FROM THE CONTACT TO THE TRAIL, stop MergeTwo with the SHORTER CHILD for the whole range 352 X < 15 A <= 472 X (X = 4^PK), for BOTH origins of the pairs (false: pinch, fold, child; true: line).
   word_tail: the one proof, from the merge's arrival (before_merge); tail_word_line: from the line's shift; tail_word_pair / site_word: from the pair site of the three other routes (any rear: free, occupied and empty roots). *)
Definition wordBandO n o Q :=
 let ka:=level n in let j:=nextEight (indexO o Q+8) in let d:=twoExtra (S (S (countO o Q))) in
 (352*4^Z.of_nat (PK ka)<15*lin3e701_range.deficit ka (j+2) (2+S d)<=472*4^Z.of_nat (PK ka))%Z.
Theorem word_tail o n Fb Q (Rr:list run) s x :
 let ka:=level n in let k:=pairsO o Q in
 let j:=nextEight (indexO o Q+8) in let d:=twoExtra (S (S (countO o Q))) in
 let h:=S (S k) in let a:=trailIndexO ka o h in
 let w:=lowerGap ka j d (bigToken s x) in
 first_dateO o ka<=Q -> 2*k+12<=cntA (S n) o -> fitsK ka (pairBase ka o k+10) ->
 stopSpec ka j d MergeTwo -> wordBandO n o Q ->
 lin3e224_rear.carryData ka (indexO o Q+8) (S (S (countO o Q))) s x -> lin3e223_cycle.gates ka (indexO o Q+8) (S (S (countO o Q))) -> (2*p4 (upperP ka)<=Z.of_nat w)%Z ->
 lin3e448_cross.arrival_data ka (j+2) (S d) ->
 exists v g rest Rt dst,lin3e448_cross.before_merge ka (j+2) (S d) w (restAt ka o (cntA (S n) o) (S (S k)) (Lres (S n) Fb)) (den Rr 0inf) -[tm]->+ dst /\
  (L6K ka<=v)%N /\ lin3e707_token.broad ka v /\
  (p4 (P0K ka)<=Z.of_N g<=64*p4 (upperP ka))%Z /\ lin3e105_skel.rN g=0 /\
  den Rt 0inf=WOv (2*PK ka+3) *> [S0]^^rest *> den Rr 0inf /\
  tailAtO o n (Lres (S n) Fb) h a (S d) v (lin3e20_zone.trailRuns [g] Rt) dst /\ lin3xh4_ssite.wordPrice ka rest.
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
 destruct (lin3xu4_merge.base_mergeW ka (j+2) (S d) K V2 Data Band left w Rr Bound)
   as (v & g & sc & Rt & Vlo & Vhi & Gb & G4 & S4 & S0 & RestLo & Up & H & Path).
 assert (V22:(2<=v)%N) by (clear - Vlo;lia).
 pose proof (lin3e704_hidden.hidden_trail ka (pairBase ka o k+10) a (S d) (v-2)%N (lin3e20_zone.trailRuns [g] Rt)
    left [v] (g+2)%N Rt K F ltac:(lia) ltac:(lia)) as Start.
 cbv zeta in Start. rewrite Ei in Start.
 specialize (Start V1 Cap ltac:(constructor;[exact V22|constructor]) ltac:(clear;lia)
   ltac:(rewrite lin3e20_zone.trailRuns_den,lin3e20_zone.trailR_one;cbn [lin3e9_ret.gapsR];
         replace (g+2-2)%N with g by (clear;lia);reflexivity)).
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
 assert (Pay:(L6K ka<=v-2)%N) by (clear - Vlo;lia).
 destruct (finish_crossO o n (Lres (S n) Fb) h a (S d) (v-2)%N _ _ A4 ltac:(lia) X N Ex Price Fits Pay Start)
   as (dst & Run & End).
 destruct (lin3f16_price.carried_token ka _ _ s x K A C) as ((T1 & T2) & T3).
 pose proof (lin3f16_price.enabled_rem ka j d K One) as X0. cbv zeta in X0.
 pose proof (lin3e38_sz.regP ka K) as R.
 pose proof (lin3e38_sz.L_A _ R) as EL. pose proof (lin3e38_sz.n_A _ R) as NA.
 pose proof (lin3e38_sz.A_big _ R) as AB.
 destruct (lin3v08_word.short_word_cost ka K) as (W1 & W2 & W3 & W4 & W5). cbv zeta in W2,W4.
 unfold lin3e774_residue.scale in S0,Up.
 set (p:=2*PK ka+2) in *.
 set (Y:=p4 (upperP ka)) in *. set (Av:=(4^Z.of_nat (PK ka))%Z) in *.
 set (XX:=(Av*Av)%Z) in *.
 assert (AX:(0<Av<=XX)%Z) by (pose proof (lin3xh4_merge.square_self Av ltac:(unfold Av;clear - AB;lia)) as SQ;fold Av in AB;fold XX in SQ;clear - AB SQ;lia).
 set (xt:=Z.of_N (bigToken s x)) in *.
 assert (Y0:(0<Y)%Z) by (unfold Y;rewrite p4_eq;apply Z.pow_pos_nonneg;lia).
 assert (Ew:(Z.of_nat w=xt+2-32*Z.of_N (LpN (PK ka))+12*Z.of_nat (PK ka)+4*lin3e92_inv.remT ka j (2+d))%Z).
 { unfold w,lowerGap. fold xt. unfold w,lowerGap in Bound. fold xt in Bound. lia. }
 destruct (lin3v08_site.short_price_arith Y XX Av (Z.of_nat (PK ka)) _ xt _ _ sc (Z.of_N (lin3e126_foldz.bneedG p))
   Up AX EL ltac:(lia) NA (conj T1 T2) T3 X0 Ew S4 S0 ltac:(lia) W3) as (Q1 & Q2).
 destruct (lin3v08_site.short_price_arith Y XX Av (Z.of_nat (PK ka)) _ xt _ _ sc (Z.of_N (lin3v07_zero.bnE p))
   Up AX EL ltac:(lia) NA (conj T1 T2) T3 X0 Ew S4 S0 W4 W5) as (Q3 & Q4).
 set (rest:=Z.to_nat (Z.of_nat w-4-sc)) in *.
 assert (Er:(Z.of_nat rest=Z.of_nat w-4-sc)%Z) by (unfold rest;lia).
 assert (E1:(Z.of_N (N.of_nat rest-lin3e126_foldz.bneedG p)=Z.of_nat w-4-sc-Z.of_N (lin3e126_foldz.bneedG p))%Z) by lia.
 assert (E2:(Z.of_N (N.of_nat rest-lin3v07_zero.bnE p)=Z.of_nat w-4-sc-Z.of_N (lin3v07_zero.bnE p))%Z) by lia.
 exists (v-2)%N,g,rest,Rt,dst.
 split.
 { exact (progress_evstep_trans _ _ _ _ Path Run). }
 split;[exact Pay|]. split.
 { unfold lin3e707_token.broad. pose proof (lin3e707_token.large_scale ka K) as (_ & _ & B2).
   pose proof (p4_eq (PK ka)) as E4. clear - Pay Vhi B2 E4 EL AB. unfold Av in *. rewrite lin3e0_fastphi.LpF_eq in Pay. lia. }
 split;[exact Gb|]. split.
 { unfold lin3e105_skel.rN. assert (E0:(g mod 4=0)%N).
   { apply N2Z.inj. rewrite N2Z.inj_mod. exact G4. }
   rewrite E0. reflexivity. }
 split;[exact H|]. split;[exact End|].
 unfold lin3xh4_ssite.wordPrice. cbv zeta. fold p Y. split.
 { unfold lin3e126_foldz.bchkG. rewrite W1. rewrite (proj2 (Nat.leb_le 3 p)) by (pose proof (proj1 R);unfold p;lia).
   rewrite (proj2 (N.leb_le _ _)) by lia. reflexivity. }
 split;[rewrite E1;exact Q1|]. split.
 { apply Nat2Z.inj;unfold lin3e105_skel.rN;rewrite N_nat_Z,N2Z.inj_mod;change (Z.of_N 4) with 4%Z;change (Z.of_nat 3) with 3%Z;rewrite E1;exact Q2. }
 split;[lia|]. split;[rewrite E2;exact Q3|].
 apply Nat2Z.inj;unfold lin3e105_skel.rN;rewrite N_nat_Z,N2Z.inj_mod;change (Z.of_N 4) with 4%Z;change (Z.of_nat 3) with 3%Z;rewrite E2;exact Q4.
Qed.

Theorem tail_word_line o n Fb Q (Rr:list run) c :
 let ka:=level n in let k:=pairsO o Q in
 let j:=nextEight (indexO o Q+8) in let d:=twoExtra (S (S (countO o Q))) in
 let h:=S (S k) in let a:=trailIndexO ka o h in
 first_dateO o ka<=Q -> 2*pairsO o (S Q)<=cntA (S n) o -> 2*k+12<=cntA (S n) o ->
 fitsK ka (pairBase ka o k+10) ->
 stopSpec ka j d MergeTwo -> wordBandO n o Q ->
 lin3i39_tail.beforeShiftO o n Fb Q (den Rr 0inf) c ->
 exists v g rest Rt dst,c -[tm]->+ dst /\
  (L6K ka<=v)%N /\ lin3e707_token.broad ka v /\
  (p4 (P0K ka)<=Z.of_N g<=64*p4 (upperP ka))%Z /\ lin3e105_skel.rN g=0 /\
  den Rt 0inf=WOv (2*PK ka+3) *> [S0]^^rest *> den Rr 0inf /\
  tailAtO o n (Lres (S n) Fb) h a (S d) v (lin3e20_zone.trailRuns [g] Rt) dst /\ lin3xh4_ssite.wordPrice ka rest.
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
 destruct (word_tail o n Fb Q Rr s x L Room2 F Test Band C A Bound Data) as (v & g & rest & Rt & dst & Path & Q0).
 exists v,g,rest,Rt,dst. split;[|exact Q0].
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
Theorem tail_word_pair n q rear c :
 let ka:=level n in let k:=18+4*q in let j:=firstIndex false k in let d:=3+2*(q+2) in
 let h:=S (S k) in let a:=trailIndexO ka false h in
 7<=ka -> q=lin3e699_guard.lastTurn ka -> stopSpec ka (20+8*(q+2)) (3+2*(q+2)) MergeTwo ->
 (352*4^Z.of_nat (PK ka)<15*lin3e701_range.deficit ka (j+2) (2+S d)<=472*4^Z.of_nat (PK ka))%Z ->
 lin3e787_pair.pairSite n q rear MergeTwo c ->
 exists v g rest Rt dst,c -[tm]->+ dst /\
  (L6K ka<=v)%N /\ lin3e707_token.broad ka v /\
  (p4 (P0K ka)<=Z.of_N g<=64*p4 (upperP ka))%Z /\ lin3e105_skel.rN g=0 /\
  den Rt 0inf=WOv (2*PK ka+3) *> [S0]^^rest *> den (lin3e20_zone.trailRuns (lin3e712_rest.previousGaps ka q) rear) 0inf /\
  tailAtO false n (Lres (S n) (lin3e91_chain.Fb1R (S n))) h a (S d) v (lin3e20_zone.trailRuns [g] Rt) dst /\ lin3xh4_ssite.wordPrice ka rest.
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
 pose proof (word_tail false n (lin3e91_chain.Fb1R (S n)) q (lin3e20_zone.trailRuns (lin3e712_rest.previousGaps ka q) rear) s x) as W.
 cbv zeta in W. unfold wordBandO in W. cbv zeta in W. fold ka in W. rewrite Ej,Ed in W.
 exact (W ltac:(exact L) Cnt F Test Band C A Bound Data).
Qed.
Theorem site_word n rear c :
 let ka:=level n in let q:=lin3e699_guard.lastTurn ka in let k:=18+4*q in let j:=firstIndex false k in let d:=3+2*(q+2) in
 let h:=S (S k) in let a:=trailIndexO ka false h in
 7<=ka -> chooseStop ka q=MergeTwo ->
 (352*4^Z.of_nat (PK ka)<15*lin3e701_range.deficit ka (j+2) (2+S d)<=472*4^Z.of_nat (PK ka))%Z ->
 lin3xs4_stop.siteR n rear c ->
 exists v g rest Rt dst,c -[tm]->+ dst /\
  (L6K ka<=v)%N /\ lin3e707_token.broad ka v /\
  (p4 (P0K ka)<=Z.of_N g<=64*p4 (upperP ka))%Z /\ lin3e105_skel.rN g=0 /\
  den Rt 0inf=WOv (2*PK ka+3) *> [S0]^^rest *> den (lin3e20_zone.trailRuns (lin3e712_rest.previousGaps ka q) rear) 0inf /\
  tailAtO false n (Lres (S n) (lin3e91_chain.Fb1R (S n))) h a (S d) v (lin3e20_zone.trailRuns [g] Rt) dst /\ lin3xh4_ssite.wordPrice ka rest.
Proof.
 intros ka q k j d h a K7 Stop Band (Test & Site). fold ka q in Test,Site. rewrite Stop in Test,Site.
 exact (tail_word_pair n q rear c K7 eq_refl Test Band Site).
Qed.
