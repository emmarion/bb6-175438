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
From L3 Require Import lin3e221_place lin3e224_rear lin3e223_cycle lin3e35_hcr lin3e21_res lin3e36_deb lin3e36_resK lin3e451_pairs lin3e26_step lin3e30_gen lin3e108_l1s lin3f01_enter.
From L3 Require lin3f01_tight lin3xu9_band lin3xu9_hstep lin3xu9_lift lin3xu9_route lin3xu9_site lin3xt6_core lin3xt6_route lin3h96_series lin3e787_pair lin3e787_after lin3e699_guard lin3e700_space lin3f01_site lin3e712_rest lin3e91_chain lin3e701_range lin3i39_tail lin3xs4_stop lin3v20_cross2 lin3h94_cross lin3e774_residue lin3e772_index lin3f11_trail lin3f11_walk lin3h94_fold lin3e224_class lin3e224_rear lin3e223_cycle lin3e308_test lin3e308_gate.
(* lin3xu9_two: THE STOP CrossTwo WHOSE CLOSING GAP TAKES THE CASCADE (480 X < 15 A, R from 4.69519 to 5; the sixth label of every such stop is the lean 6 L_P), for BOTH origins of the pairs.
   two_tail : from the slot behind the crossing; two_line : from the line's shift; two_pair : from the pair site of the three other routes (any rear).
   Same conclusion as lin3xu9_site.drop_tail, so every reading of a MergeTwo stop serves CrossTwo unchanged.
   series_high : the trail behind it is whole.  Mentions no margin / rOK / commonT. *)
Local Opaque lin3xu9_band.high_window.
Lemma rest_split ka o N h a l : 3<=ka -> firstIndex o h=i0K ka+a -> 2*h+2<=N ->
 restAt ka o N h l=resS26 (restAt ka o N (S h) l) (chks (P0K ka) (dK ka) (G0K ka) a 1).
Proof.
 intros K X H. unfold restAt. rewrite X. replace (N-2*h) with (2*1+(N-2*S h)) by lia. rewrite (pair_suffix ka l 1 a (N-2*S h) K).
 replace (firstIndex o (S h)) with (i0K ka+(a+2*1)) by (unfold firstIndex in *;lia). reflexivity.
Qed.
Definition twoBand ka i t := (19208*Yq ka i t<=4091*2^pK ka)%Z.
(* what the two enabled tests of the stop say about the index two on *)
Lemma high_gate ka j d : 3<=ka -> lin3e224_class.largeExp ka j d -> ~lin3e221_blocks.enables ka (j+2) (S d) -> twoBand ka (j+2) (2+S d) ->
 (2^pK ka<=5*Yq ka (j+2) (2+S d))%Z /\ (capK ka<=tokJ ka (j+2) (S d+1))%Z.
Proof.
 intros K Lg Bad Bd. pose proof (lin3e308_test.four_valid _ _ _ Lg) as V. unfold twoBand in Bd.
 pose proof (V (j+2) (S d) ltac:(lia)) as V2.
 assert (Ex:expOK (j+2) (2+S d)) by (unfold lin3e224_class.largeExp in Lg;unfold expOK;lia).
 split.
 - pose proof (lin3e787_stop.crossing_amount ka (j+2) (S d) K V2) as C. unfold lin3e308_gate.amount in C.
   destruct (Z_lt_le_dec (5*Yq ka (j+2) (2+S d)) (2^pK ka)) as [L|L];[exfalso;exact (Bad (proj2 C L))|exact L].
 - unfold lin3e224_class.largeExp in Lg.
   pose proof (lin3e134_tok.Yq_j1 ka K (j+2) (2+d) ltac:(lia) ltac:(unfold lin3e134_tok.expZ;lia)) as J1. replace (S (2+d)) with (2+S d) in J1 by lia.
   pose proof (lin3e92_inv.Yq_pos ka K (j+2) (2+S d) ltac:(lia) Ex) as Y0.
   apply (proj2 (lin3e134_tok.cross_Y ka K (j+2) (S d+1) ltac:(lia) ltac:(unfold lin3e134_tok.expZ;lia))).
   replace (S d+1) with (2+d) by lia. lia.
Qed.
(* the trail behind a crossing or a merge whose next index pays: lin3xh4_ser.series_shortO2 with the two facts it uses in place of the test MergeTwo *)
Theorem series_high o n Q g :
 let ka:=level n in let m:=S n in let k:=pairsO o Q in
 let j:=nextEight (indexO o Q+8) in let d:=twoExtra (S (S (countO o Q))) in
 let h:=S (S k) in let t:=S d in let a:=trailIndexO ka o h in let u:=turnsLeftO o m h in let i:=i0K ka+(a-2) in
 first_dateO o ka<=Q -> 2*k+12<=cntA m o ->
 (2^pK ka<=160*Yq ka (j+2) (2+t))%Z -> (capK ka<=tokJ ka (j+2) (t+1))%Z -> (L6K ka<=g)%N ->
 (lin3f11_walk.seriesW ka g t (tailSeedO o m+1) u (trlO ka i t g [] (lin3h94_fold.finalPlanO o n h)) /\
  1<=u /\ 2*t+2*u<=cntA m o+2 /\ i=j+2) /\
 (4<=a /\ firstIndex o h=i0K ka+a /\ expOK i (2+t) /\ headFitsO o n h t).
Proof.
 intros ka m k j d h t a u i L Room2 P2 C Pay.
 assert (K:3<=ka) by (unfold ka,level;lia).
 assert (Og:origin o<=1) by (destruct o;cbn [origin];lia).
 assert (Facts:4<=a /\ firstIndex o h=i0K ka+a /\ i=j+2 /\ 2*t<=firstIndex o h+2).
 { apply correct_dateO in L.
   unfold i,a,t,trailIndexO,pairBase,firstIndex,h,k,pairsO,j,nextEight,indexO,i0K,d,twoExtra,countO.
   pose proof (Nat.Div0.mul_div_le ka 2). lia. }
 destruct Facts as (A4 & X & Ei & Td).
 assert (Lg:lin3e224_class.largeExp ka j d).
 { apply correct_dateO in L. unfold lin3e224_class.largeExp,j,d,nextEight,twoExtra,indexO,countO. lia. }
 unfold lin3e224_class.largeExp in Lg.
 assert (Ex:expOK i (2+t)) by (unfold expOK,t;lia).
 rewrite <-Ei in P2,C.
 assert (Pos:(0<2^pK ka)%Z) by (apply Z.pow_pos_nonneg;unfold pK;lia).
 assert (N:2*h+4<=cntA m o) by (unfold h;lia).
 assert (M:m+3=ka) by (unfold m,ka,level;lia).
 destruct (turns_specO o m h N) as (U & Lc). fold u in U,Lc.
 assert (Z:cntA m o+origin o=i0K ka+a+2*u+leftCountO o m) by (unfold firstIndex in X;lia).
 pose proof (align_lastO o m i u ltac:(unfold i;lia)) as H. rewrite M in H.
 destruct (seed_casesO o m) as (B & D). rewrite M in D.
 assert (Fits:headFitsO o n h t).
 { unfold headFitsO. fold ka m u. destruct u as [|v0];[lia|]. replace (S v0-1) with v0 by lia.
   apply lin3f01_tight.slack_room. unfold lin3f01_tight.firstCount.
   exact (lin3e705_price.count_room ka i t _ _ v0 B D ltac:(unfold t;lia) Ex H P2). }
 split;[|exact (conj A4 (conj X (conj Ex Fits)))].
 split;[|split;[exact U|split;[unfold firstIndex in *;lia|exact Ei]]].
 unfold lin3h94_fold.finalPlanO. fold m ka u.
 destruct u as [|v] eqn:Eu;[lia|]. replace (S v-1) with v by lia.
 assert (Tight:(2^pK ka<=1280*Yq ka i (2+t))%Z) by lia.
 pose proof (lin3f01_tight.count_tight ka i t _ _ v B D Ex H Tight) as Ct.
 assert (Sl:lin3f01_tight.firstCount ka (tailOffsetO o m) (tailSeedO o m) v+2<=t).
 { unfold lin3f01_tight.firstCount. exact (lin3e705_price.count_room ka i t _ _ v B D ltac:(unfold t;lia) Ex H P2). }
 assert (Ex1:expOK i (t+1)) by (unfold expOK in *;lia).
 exact (lin3f11_trail.plan_seriesW ka _ _ v i t g K B D Ct (or_introl Sl) H Ex1 Pay C).
Qed.
Theorem two_tail o n Fb Q (Rr:list run) s x c :
 let ka:=level n in let k:=pairsO o Q in
 let j:=nextEight (indexO o Q+8) in let d:=twoExtra (S (S (countO o Q))) in
 let h:=S (S k) in let a:=trailIndexO ka o h in
 let w:=lowerGap ka j d (bigToken s x) in
 first_dateO o ka<=Q -> 2*k+12<=cntA (S n) o -> fitsK ka (pairBase ka o k+10) ->
 lin3e787_stop.stopSpec ka j d lin3e787_stop.CrossTwo -> twoBand ka (j+2) (2+S d) ->
 lin3e224_rear.carryData ka (indexO o Q+8) (S (S (countO o Q))) s x -> lin3e223_cycle.gates ka (indexO o Q+8) (S (S (countO o Q))) -> (2*p4 (upperP ka)<=Z.of_nat w)%Z ->
 slot n o (S k) (S d) (Placed w) (Lres (S n) Fb) (den Rr 0inf) c ->
 exists vs g p rest Rt dst,c -[tm]->+ dst /\ 2<=length vs+1 /\
  lin3xu9_route.dropsRear ka vs g p rest Rt Rr /\
  tailAtO o n (Lres (S n) Fb) h a (S d) (L6K ka) (lin3e20_zone.trailRuns (vs++[g]) Rt) dst.
Proof.
 intros ka k j d h a w L Room2 F (One & Bad) Band C A Bound Sl.
 assert (K:3<=ka) by (unfold ka,level;lia).
 assert (Og:origin o<=1) by (destruct o;cbn [origin];lia).
 assert (Lg:lin3e224_class.largeExp ka j d).
 { pose proof L as L'. apply correct_dateO in L'. unfold lin3e224_class.largeExp,j,d,nextEight,twoExtra,indexO,countO. lia. }
 destruct (high_gate ka j d K Lg Bad Band) as (P5 & Cap).
 pose proof (lin3e308_test.four_valid _ _ _ Lg) as V.
 assert (Pos:(0<2^pK ka)%Z) by (apply Z.pow_pos_nonneg;unfold pK;lia).
 destruct (series_high o n Q (L6K ka) L Room2 ltac:(fold ka j d;lia) Cap (N.le_refl _)) as ((_ & _ & _ & Ei) & (A4 & X & Ex & Fits)).
 fold ka k j d in Ei,A4,X,Ex,Fits. fold h in Ei,A4,X,Ex,Fits. fold a in Ei,A4,X,Ex.
 set (a1:=trailIndexO ka o (S k)).
 assert (Fa:i0K ka+4<=firstIndex o (S k) /\ 4<=a1 /\ firstIndex o (S k)=i0K ka+a1 /\ i0K ka+(a1-2)=j /\ a1+2=a /\ a1<=pairBase ka o k+10 /\ a1+2<=pairBase ka o k+10+1).
 { pose proof L as L'. apply correct_dateO in L'. unfold a1,a,trailIndexO,pairBase,h,firstIndex,k,pairsO,j,nextEight,indexO,i0K.
   pose proof (Nat.Div0.mul_div_le ka 2). lia. }
 destruct Fa as (I1 & A1 & X1 & E1 & Ea & Fn & Fn1).
 assert (V1:valOKh ka (i0K ka+(a1-2)) (S d+1)) by (rewrite E1;replace (S d+1) with (2+d) by lia;apply V;lia).
 destruct (placed_trailO o n (S k) (S d) w (Lres (S n) Fb) Rr c (pairBase ka o k+10) I1 F Fn ltac:(lia) V1 Sl) as (_ & Start).
 fold ka a1 in Start.
 assert (Hc:2*S k+2<=cntA (S n) o) by lia.
 rewrite (rest_split ka o _ (S k) a1 _ K X1 Hc) in Start. fold h in Start.
 rewrite lin3f12_gap.six_gap in Start.
 assert (E6:L6K ka=(6*lin3b1_jump.LpN (PK ka))%N) by (rewrite <-lin3e0_fastphi.LpF_eq;reflexivity).
 rewrite E6 in Start.
 (* the numbers *)
 assert (Ex2:expOK (j+2) (2+S d)) by (rewrite <-Ei;exact Ex).
 destruct (lin3xu9_band.high_window ka (j+2) (2+S d) K ltac:(lia) Ex2 Band P5) as (Lo & Up & i0 & I2 & Str).
 destruct (lin3f16_price.carried_token ka _ _ s x K A C) as ((T1 & T2) & T3).
 pose proof (lin3f16_price.enabled_rem ka j d K One) as X0. cbv zeta in X0.
 pose proof (lin3e38_sz.regP ka K) as R.
 pose proof (lin3e38_sz.L_A _ R) as EL. pose proof (lin3e38_sz.n_A _ R) as NA. pose proof (lin3e38_sz.A_big _ R) as AB.
 pose proof (lin3xu9_lift.upper_square ka K) as Uq. unfold lin3e774_residue.scale in Uq.
 assert (Gs:lin3xu9_lift.gapSize ka w).
 { unfold lin3xu9_lift.gapSize. split;[split;[exact Bound|]|].
   - unfold w,lowerGap. unfold w,lowerGap in Bound. set (Av:=(4^Z.of_nat (PK ka))%Z) in *.
     assert (AX:(Av<=Av*Av)%Z) by (rewrite <-(Z.mul_1_l Av) at 1;apply Z.mul_le_mono_nonneg_r;lia). lia.
   - assert (Ew:(Z.of_nat w=Z.of_N (bigToken s x)-2+(1-8*Z.of_N (LpN (PK ka))+3*Z.of_nat (PK ka)+lin3e92_inv.remT ka j (2+d))*4)%Z).
     { pose proof (p4_eq (upperP ka)) as Yp. pose proof (Z.pow_pos_nonneg 4 (Z.of_nat (upperP ka)) ltac:(lia) ltac:(lia)) as Yq0. unfold w,lowerGap. unfold w,lowerGap in Bound. lia. }
     rewrite Ew,Z.mod_add by lia. exact T3. }
 replace (2+S d) with (d+3) in Lo,Up,Str,Ex2 by lia. rewrite <-E1 in Lo,Up,Str,Cap.
 assert (Exi:expOK (i0K ka+(a1-2)) (S d+1)) by (rewrite E1;unfold expOK in *;lia).
 assert (V2:valOKh ka (i0K ka+(a1-2)+2) (d+3)) by (rewrite E1;replace (d+3) with (2+S d) by lia;apply V;lia).
 replace (S d+1) with (d+2) in Cap by lia.
 destruct (lin3xu9_hstep.high_step ka (pairBase ka o k+10) K F i0 a1 d w Rr _ c A1 Fn1 ltac:(unfold d,twoExtra;lia) Exi Cap V2 Lo Up I2 Str Gs Start)
   as (vs & g & p & rest & Rt & c1 & Run1 & Lv & Rear & At1).
 rewrite Ea in At1. replace (d+1) with (S d) in At1 by lia.
 assert (N:2*h+4<=cntA (S n) o) by (unfold h;lia).
 assert (Price:(2^pK ka<=1280*Yq ka (i0K ka+(a-2)) (2+S d))%Z) by (rewrite Ei;lia).
 destruct (finish_crossO o n (Lres (S n) Fb) h a (S d) (L6K ka) _ _ A4 ltac:(lia) X N Ex Price Fits (N.le_refl _) At1) as (dst & Run & End).
 exists vs. exists g. exists p. exists rest. exists Rt. exists dst. split;[exact (progress_evstep_trans _ _ _ _ Run1 Run)|].
 split;[lia|]. split;[exact Rear|exact End].
Qed.
Theorem two_line o n Fb Q (Rr:list run) c :
 let ka:=level n in let k:=pairsO o Q in
 let j:=nextEight (indexO o Q+8) in let d:=twoExtra (S (S (countO o Q))) in
 let h:=S (S k) in let a:=trailIndexO ka o h in
 first_dateO o ka<=Q -> 2*pairsO o (S Q)<=cntA (S n) o -> 2*k+12<=cntA (S n) o -> fitsK ka (pairBase ka o k+10) ->
 lin3e787_stop.stopSpec ka j d lin3e787_stop.CrossTwo -> twoBand ka (j+2) (2+S d) ->
 lin3i39_tail.beforeShiftO o n Fb Q (den Rr 0inf) c ->
 exists vs g p rest Rt dst,c -[tm]->+ dst /\ 2<=length vs+1 /\
  lin3xu9_route.dropsRear ka vs g p rest Rt Rr /\
  tailAtO o n (Lres (S n) Fb) h a (S d) (L6K ka) (lin3e20_zone.trailRuns (vs++[g]) Rt) dst.
Proof.
 intros ka k j d h a L Count Room2 F Test Band Bs.
 destruct (lin3v20_cross2.cross_shift o n Fb Q Rr c L Count F (proj1 Test) Bs) as (c0 & Run & (A & s & x & C & Bound & Sl)).
 destruct (two_tail o n Fb Q Rr s x c0 L Room2 F Test Band C A Bound Sl) as (vs & g & p & rest & Rt & dst & Run2 & Q0).
 exists vs. exists g. exists p. exists rest. exists Rt. exists dst. split;[exact (progress_trans _ _ _ _ Run Run2)|exact Q0].
Qed.
Theorem two_pair n q rear c :
 let ka:=level n in let k:=18+4*q in let j:=firstIndex false k in let d:=3+2*(q+2) in
 let h:=S (S k) in let a:=trailIndexO ka false h in
 7<=ka -> q=lin3e699_guard.lastTurn ka -> lin3e787_stop.stopSpec ka (20+8*(q+2)) (3+2*(q+2)) lin3e787_stop.CrossTwo -> twoBand ka (j+2) (2+S d) ->
 lin3e787_pair.pairSite n q rear lin3e787_stop.CrossTwo c ->
 exists vs g p rest Rt dst,c -[tm]->+ dst /\ 2<=length vs+1 /\
  lin3xu9_route.dropsRear ka vs g p rest Rt (lin3e20_zone.trailRuns (lin3e712_rest.previousGaps ka q) rear) /\
  tailAtO false n (Lres (S n) (lin3e91_chain.Fb1R (S n))) h a (S d) (L6K ka) (lin3e20_zone.trailRuns (vs++[g]) Rt) dst.
Proof.
 intros ka k j d h a K7 Eq Test Band (A & s & x & C & Bound & After). fold ka in A,C,Bound,After.
 pose proof (lin3e700_space.room_to_cross n K7) as Room. fold ka in Room. rewrite <-Eq in Room.
 pose proof (lin3f01_site.last_room n K7) as Cnt. fold ka in Cnt. rewrite <-Eq in Cnt.
 destruct (lin3f01_site.turn_facts n q Room) as (K & J & _ & _ & F & _). fold ka in K,J,F.
 pose proof (proj1 Room) as L. fold ka in L.
 cbv beta iota zeta delta [lin3e787_after.afterFirst] in After. fold ka in After.
 assert (Ej:nextEight (indexO false q+8)=j) by (unfold nextEight,indexO,j,k,firstIndex;cbn [origin];lia).
 assert (Ed:twoExtra (S (S (countO false q)))=d) by (unfold twoExtra,countO,d;cbn [origin];lia).
 assert (Ej2:20+8*(q+2)=j) by (unfold j,k,firstIndex;cbn [origin];lia).
 fold d in Test. rewrite Ej2 in Test.
 pose proof (two_tail false n (lin3e91_chain.Fb1R (S n)) q (lin3e20_zone.trailRuns (lin3e712_rest.previousGaps ka q) rear) s x c) as W.
 cbv zeta in W. fold ka in W. rewrite Ej,Ed in W.
 exact (W ltac:(exact L) Cnt F Test Band C A Bound After).
Qed.
(* THE TWO STOPS TOGETHER: 352 X < 15 A <= 511.17 X, i.e. R from 4.69519 to 6.818, no seam at R = 5 *)
Definition dropStop ka j d :=
 lin3e787_stop.stopSpec ka j d lin3e787_stop.MergeTwo /\ (352*4^Z.of_nat (PK ka)<15*lin3e701_range.deficit ka (j+2) (2+S d))%Z \/
 lin3e787_stop.stopSpec ka j d lin3e787_stop.CrossTwo /\ twoBand ka (j+2) (2+S d).
Lemma lean_broad ka : 7<=ka -> lin3e707_token.broad ka (L6K ka).
Proof.
 intro K. pose proof (lin3e38_sz.regP ka ltac:(lia)) as Rg. pose proof (lin3e38_sz.L_A _ Rg) as LA. pose proof (p4_eq (PK ka)) as Ep. pose proof (p4_eq (P0K ka)) as Eo.
 assert (E:Z.of_N (L6K ka)=(6*Z.of_N (LpN (PK ka)))%Z) by (rewrite lin3e0_fastphi.LpF_eq;lia).
 pose proof (Z.pow_le_mono_r 4 (Z.of_nat (P0K ka)) (Z.of_nat (PK ka)) ltac:(lia) ltac:(unfold PK;lia)) as Mo.
 pose proof (Z.pow_pos_nonneg 4 (Z.of_nat (P0K ka)) ltac:(lia) ltac:(lia)) as Po.
 unfold lin3e707_token.broad. rewrite E,?Ep,?Eo. lia.
Qed.
Theorem any_line n Fb Q (Rr:list run) c : let o:=true in
 let ka:=level n in let k:=pairsO o Q in
 let j:=nextEight (indexO o Q+8) in let d:=twoExtra (S (S (countO o Q))) in
 let h:=S (S k) in let a:=trailIndexO ka o h in
 7<=ka -> first_dateO o ka<=Q -> 2*pairsO o (S Q)<=cntA (S n) o -> 2*k+12<=cntA (S n) o -> fitsK ka (pairBase ka o k+10) ->
 dropStop ka j d -> lin3i39_tail.beforeShiftO o n Fb Q (den Rr 0inf) c ->
 exists v vs g p rest Rt dst,c -[tm]->+ dst /\ (L6K ka<=v)%N /\ lin3e707_token.broad ka v /\
  lin3xu9_route.dropsRear ka vs g p rest Rt Rr /\
  tailAtO o n (Lres (S n) Fb) h a (S d) v (lin3e20_zone.trailRuns (vs++[g]) Rt) dst.
Proof.
 intros o ka k j d h a K7 L Count Room2 F [(Test & Band)|(Test & Band)] Bs.
 - exact (lin3xu9_site.tail_drop_line o n Fb Q Rr c L Count Room2 F Test Band Bs).
 - destruct (two_line o n Fb Q Rr c L Count Room2 F Test Band Bs) as (vs & g & p & rest & Rt & dst & Run & _ & Rear & At).
   exists (L6K ka). exists vs. exists g. exists p. exists rest. exists Rt. exists dst. split;[exact Run|]. split;[apply N.le_refl|]. split;[exact (lean_broad ka K7)|exact (conj Rear At)].
Qed.
Definition dropChoice ka q := let j:=20+8*(q+2) in let d:=3+2*(q+2) in
 lin3e787_stop.chooseStop ka q=lin3e787_stop.MergeTwo /\ (352*4^Z.of_nat (PK ka)<15*lin3e701_range.deficit ka (j+2) (2+S d))%Z \/
 lin3e787_stop.chooseStop ka q=lin3e787_stop.CrossTwo /\ twoBand ka (j+2) (2+S d).
Lemma choice_stop ka q : 7<=ka -> lin3e699_guard.lastTurn ka=q -> dropChoice ka q -> dropStop ka (20+8*(q+2)) (3+2*(q+2)).
Proof.
 intros K Q D. pose proof (lin3e787_stop.stop_exact ka q K Q) as E. destruct D as [(Em & B)|(Em & B)];rewrite Em in E;[left|right];exact (conj E B).
Qed.
Theorem any_site n rear c :
 let ka:=level n in let q:=lin3e699_guard.lastTurn ka in let k:=18+4*q in let j:=20+8*(q+2) in let d:=3+2*(q+2) in
 let h:=S (S k) in let a:=trailIndexO ka false h in
 7<=ka -> dropChoice ka q -> lin3xs4_stop.siteR n rear c ->
 exists v vs g p rest Rt dst,c -[tm]->+ dst /\ (L6K ka<=v)%N /\ lin3e707_token.broad ka v /\
  lin3xu9_route.dropsRear ka vs g p rest Rt (lin3e20_zone.trailRuns (lin3e712_rest.previousGaps ka q) rear) /\
  tailAtO false n (Lres (S n) (lin3e91_chain.Fb1R (S n))) h a (S d) v (lin3e20_zone.trailRuns (vs++[g]) Rt) dst.
Proof.
 intros ka q k j d h a K7 Ds (Test0 & Site). fold ka q in Test0,Site. fold j d in Test0.
 assert (Ej:firstIndex false k=j) by (unfold firstIndex,k,j;cbn [origin];lia).
 unfold dropChoice in Ds. cbv zeta in Ds. fold j d in Ds.
 destruct Ds as [(Em & Band)|(Em & Band)];rewrite Em in Test0,Site;rewrite <-Ej in Band.
 - exact (lin3xu9_site.tail_drop_pair n q rear c K7 eq_refl Test0 Band Site).
 - destruct (two_pair n q rear c K7 eq_refl Test0 Band Site) as (vs & g & p & rest & Rt & dst & Run & _ & Rear & At).
   exists (L6K ka). exists vs. exists g. exists p. exists rest. exists Rt. exists dst. split;[exact Run|]. split;[apply N.le_refl|]. split;[exact (lean_broad ka K7)|exact (conj Rear At)].
Qed.
(* the reading, any route *)
Theorem any_drops o n (RT:lin3xt6_route.Route o n) Fb Q v vs g p rest R Rr :
 let ka:=level n in let k:=pairsO o Q in
 let j:=nextEight (indexO o Q+8) in let d:=twoExtra (S (S (countO o Q))) in
 let h:=S (S k) in let a:=trailIndexO ka o h in let u:=turnsLeftO o (S n) h in
 first_dateO o ka<=Q -> 2*k+12<=cntA (S n) o -> dropStop ka j d -> 4<=u ->
 (L6K ka<=v)%N -> lin3e707_token.broad ka v -> lin3xu9_route.dropsRear ka vs g p rest R Rr ->
 lin3xt6_route.rt_land RT Fb h a (S d) v (lin3e20_zone.trailRuns (vs++[g]) R) (lin3xu9_route.dropsP RT u (S d)) Rr.
Proof.
 intros ka k j d h a u L Room2 [(Test & _)|((_ & Bad) & Band)] U4 Pay Bv Rear.
 - exact (lin3xu9_route.merge_drops o n RT Fb Q v vs g p rest R Rr L Room2 Test U4 Pay Bv Rear).
 - assert (K:3<=ka) by (unfold ka,level;lia).
   assert (Lg:lin3e224_class.largeExp ka j d).
   { pose proof L as L'. apply correct_dateO in L'. unfold lin3e224_class.largeExp,j,d,nextEight,twoExtra,indexO,countO. destruct o;cbn [origin] in *;lia. }
   destruct (high_gate ka j d K Lg Bad Band) as (P5 & Cap).
   assert (Pos:(0<2^pK ka)%Z) by (apply Z.pow_pos_nonneg;unfold pK;lia).
   destruct (series_high o n Q v L Room2 ltac:(fold ka j d;lia) Cap Pay) as ((Ser & _ & Sm & _) & (A4 & Xa & _ & _)).
   cbv zeta in Ser,Sm,A4,Xa. fold ka k j d in Ser,Sm,A4,Xa. fold h in Ser,Sm,A4,Xa. fold a u in Ser,Sm,A4,Xa.
   pose proof (lin3h96_series.count_smallO o n) as Cs. fold ka in Cs.
   exact (lin3xu9_route.drops_route o n RT Fb h a (S d) v vs g p rest R Rr A4 Xa ltac:(unfold h;clear - Room2;lia) Ser ltac:(fold u;fold ka;clear - Sm Cs U4;lia) ltac:(fold ka;clear - Sm Cs U4;lia) Bv Rear).
Qed.
