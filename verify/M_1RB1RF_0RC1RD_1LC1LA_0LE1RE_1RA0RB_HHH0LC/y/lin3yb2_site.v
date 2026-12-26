From BusyCoq Require TM.
From L3 Require lin3e35_wok.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e221_loop lin3e35_kap lin3e36_res lin3e92_inv lin3e92_crossz lin3e83_law lin3e108_l1s.
Import ListNotations.
From L3 Require Import lin3e37_lean lin3e9_unit lin3e137_cnt lin3e134_fast lin3e134_era lin3e368_origin lin3e451_pairs lin3e705_trail lin3e705_end lin3f01_tight lin3f01_trail lin3e134_tok lin3e134_pat lin3e108_l1b lin3e134_end lin3e478_ratio lin3e478_gen lin3e478_seed lin3e478_moves.
Local Open Scope nat_scope.
From Coq Require Import Bool.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
From L3 Require lin3ya9_ltrail lin3xu9_lift lin3v20_cross2 lin3e224_rear lin3e223_cycle lin3f16_price lin3e38_sz lin3f27_link lin3xe0_num lin3xv3_lwin lin3xv8_fall lin3xw6_chain.
From L3 Require lin3e708_shape lin3e708_spacing lin3f11_trail lin3e26_step lin3e30_gen lin3e35_hcr lin3e707_token lin3e9_inv lin3b2_rle lin3e0_fastphi lin3w24_room.
From L3 Require Import lin3b1_jump lin3e89_tokj lin3e93_sweep lin3e108_end lin3xe0_step lin3v09_head lin3xv8_fstep lin3xe0_trail.
Local Open Scope nat_scope.
From L3 Require Import lin3h05_origin lin3h94_tail lin3h94_fold lin3e787_stop lin3e227_relay lin3e223_place lin3e224_class lin3e308_test.
From L3 Require lin3f01_enter lin3ya9_plan lin3ya9_site lin3xw6_site lin3xw6_trail lin3f12_gap lin3f01_enter lin3f15_child lin3e105_skel lin3e51_wakef lin3xv3_num lin3i39_tail lin3e222_pair lin3e36_resK lin3e96_ind lin3e17_val.
From L3 Require Import lin3ya9_ltrail lin3e221_place lin3e222_child lin3e222_pair lin3e223_cycle lin3e224_rear lin3e220_choice lin3e223_token lin3f01_site lin3e787_after lin3e787_pair lin3e787_site.
(* lin3yb2_site: THE LATE AND NESTED LATE SITE FROM ANY CLOSED CROSSING'S SLOT, the slot's rear Rp an argument, any origin of the pairs.
   late_slot       : a slot at pair h with gap w (Placed w) and any rear Rp becomes the ORDINARY trail at pair h+1 (head token L6K, train A mm+1 markers shorter, then w and Rp).
   two_fallO       : CrossTwo (pair k+1, index two on, gap lowerGap, rear = the older rows), from the state behind the crossing;  two_fall_line: from the line's shift;  two_fall_pair: from the pair site of the three other routes.
   four_fallO_again: lin3ya9_ltrail.four_fallO, the same type, as the instance CrossFour (pair k+3, index six on, gap produced, rear = the older word).  No register, no level cap. *)
Local Notation run := lin3b2_rle.run.
Theorem late_slot o mm bs Lf g n Fb h i t w (Rp:list run) F c :
 let ka:=level n in let a:=trailIndexO ka o h in let T:=tokJ ka (i+2) (t+2) in
 7<=ka -> 1<=t -> i0K ka+4<=firstIndex o h -> lin3e36_resK.fitsK ka F -> a<=F -> 4<=a -> firstIndex o h=i0K ka+a -> i0K ka+(a-2)=i -> 2*S h+4<=cntA (S n) o ->
 valOKh ka i (t+1) -> expOK i (2+t) -> (2^pK ka<=1280*Yq ka i (2+t))%Z -> (capK ka<=tokJ ka (i+2) (t+1))%Z ->
 S mm<=PK ka -> lin3xw6_chain.headOK ka T (firstn (S mm) (lin3e17_val.dtsN (PK ka))) bs Lf g ->
 slot n o h t (Placed w) (lin3e96_ind.Lres (S n) Fb) (lin3b2_rle.den Rp 0inf) c ->
 exists dst,c -[tm]->* dst /\
  tailAtO o n (lin3e96_ind.Lres (S n) Fb) (S h) (a+2) t (L6K ka) (fallObjE ka T bs Lf g [] (lin3xw6_site.shortTrainN ka (S mm) w Rp)) dst /\
  turnsLeftO o (S n) h=S (turnsLeftO o (S n) (S h)) /\
  seriesL ka t (tailSeedO o (S n)+1) (turnsLeftO o (S n) h) (trlO ka (i0K ka+(a+2-2)) t (L6K ka) [] (finalPlanO o n (S h))).
Proof.
 intros ka a T K7 T1 I1 Ft Fn A4 X Ei N V1 Ex Price Cp Mb Wn Sl.
 destruct (placed_trailO o n h t w (lin3e96_ind.Lres (S n) Fb) Rp c F I1 Ft Fn T1 ltac:(fold ka a;rewrite Ei;exact V1) Sl) as (_ & Start).
 fold ka a in Start. rewrite lin3f12_gap.six_gap in Start.
 destruct (finish_cross_fallO o _ bs Lf g n (lin3e96_ind.Lres (S n) Fb) h a t _ (lin3xw6_site.shortTrainN ka (S mm) w Rp) c K7 A4 T1 X N ltac:(fold ka;rewrite Ei;exact Ex) ltac:(fold ka;rewrite Ei;exact Price) ltac:(fold ka;rewrite Ei;exact Cp)
   ltac:(fold ka;rewrite Ei;exact Wn) (lin3xw6_site.train_firstN ka (S mm) w _ Mb) Start) as (dst & Run & End & Tu & Ser).
 fold ka in End,Ser. rewrite Ei in End. exists dst. exact (conj Run (conj End (conj Tu Ser))).
Qed.
Local Notation prepared o n Q := (first_dateO o (level n)<=Q /\ 2*pairsO o (S Q)<=cntA (S n) o /\ 2*pairsO o Q+12<=cntA (S n) o /\ lin3e36_resK.fitsK (level n) (pairBase (level n) o (pairsO o Q)+10)).
(* CrossTwo *)
Theorem two_fallO o mm bs Lf g n Fb Q (Rr:list run) s x c :
 let ka:=level n in let k:=pairsO o Q in
 let j:=nextEight (indexO o Q+8) in let d:=twoExtra (S (S (countO o Q))) in
 let h:=S k in let a:=trailIndexO ka o h in let t:=S d in let T:=tokJ ka (j+2) (t+2) in let w:=lowerGap ka j d (bigToken s x) in
 7<=ka -> first_dateO o ka<=Q -> 2*k+12<=cntA (S n) o -> lin3e36_resK.fitsK ka (pairBase ka o k+10) -> stopSpec ka j d CrossTwo ->
 (60*Yq ka (j+2) (2+t)<13*2^pK ka)%Z -> S mm<=PK ka -> (expOK (j+2) (t+2) -> lin3xw6_chain.headOK ka T (firstn (S mm) (lin3e17_val.dtsN (PK ka))) bs Lf g) ->
 lin3e224_rear.carryData ka (indexO o Q+8) (S (S (countO o Q))) s x -> lin3e223_cycle.gates ka (indexO o Q+8) (S (S (countO o Q))) -> (2*lin3e93_sweep.p4 (upperP ka)<=Z.of_nat w)%Z ->
 slot n o h t (Placed w) (lin3e96_ind.Lres (S n) Fb) (lin3b2_rle.den Rr 0inf) c ->
 exists dst,c -[tm]->* dst /\ lin3xv3_num.gapSizeR ka w /\
  tailAtO o n (lin3e96_ind.Lres (S n) Fb) (S h) (a+2) t (L6K ka) (fallObjE ka T bs Lf g [] (lin3xw6_site.shortTrainN ka (S mm) w Rr)) dst /\
  turnsLeftO o (S n) h=S (turnsLeftO o (S n) (S h)) /\
  seriesL ka t (tailSeedO o (S n)+1) (turnsLeftO o (S n) h) (trlO ka (i0K ka+(a+2-2)) t (L6K ka) [] (finalPlanO o n (S h))) /\
  4<=a /\ firstIndex o h=i0K ka+a /\ 2*S h+4<=cntA (S n) o /\ expOK (j+2) (t+2).
Proof.
 intros ka k j d h a t T w K7 L Room2 F (One & Bad) Lo Mb Win C A Bound Sl.
 assert (K:3<=ka) by (clear - K7;lia). assert (Og:origin o<=1) by (destruct o;cbn [origin];lia).
 assert (Lg:lin3e224_class.largeExp ka j d).
 { pose proof L as L'. apply correct_dateO in L'. unfold lin3e224_class.largeExp,j,d,nextEight,twoExtra,indexO,countO. lia. }
 pose proof (lin3e308_test.four_valid _ _ _ Lg) as V. unfold lin3e224_class.largeExp in Lg.
 assert (Fa:i0K ka+4<=firstIndex o h /\ 4<=a /\ firstIndex o h=i0K ka+a /\ i0K ka+(a-2)=j /\ a<=pairBase ka o k+10).
 { pose proof L as L'. apply correct_dateO in L'. unfold a,trailIndexO,pairBase,h,firstIndex,k,pairsO,j,nextEight,indexO,i0K.
   pose proof (Nat.Div0.mul_div_le ka 2). lia. }
 destruct Fa as (I1 & A4 & X & Ei & Fn).
 assert (Mp:(0<2^pK ka)%Z) by (apply Z.pow_pos_nonneg;unfold pK;lia).
 assert (N:2*S h+4<=cntA (S n) o) by (unfold h;clear - Room2;lia).
 assert (Ex2:expOK (j+2) (t+2)) by (unfold expOK,t;lia).
 assert (Ex:expOK j (2+t)) by (unfold expOK,t;lia).
 assert (V1:valOKh ka j (t+1)) by (unfold t;replace (S d+1) with (2+d) by lia;apply V;lia).
 assert (Price:(2^pK ka<=1280*Yq ka j (2+t))%Z).
 { apply (lin3f01_enter.cross_fail ka j t K);[unfold t;apply V;lia|exact Ex|exact Bad]. }
 pose proof (lin3e134_tok.Yq_j1 ka K (j+2) (1+t) ltac:(lia) ltac:(unfold lin3e134_tok.expZ,expOK in *;lia)) as B1.
 pose proof (lin3e134_tok.Yq_i2 ka K j (2+t) ltac:(unfold lin3e134_tok.expZ,expOK in *;lia)) as Y5.
 assert (Cp:(capK ka<=tokJ ka (j+2) (t+1))%Z).
 { apply (proj2 (lin3e134_tok.cross_Y ka K (j+2) (t+1) ltac:(lia) ltac:(unfold lin3e134_tok.expZ,expOK in *;lia))).
   replace (2+t) with (S (1+t)) in Lo,Y5,Price by lia. replace (t+1) with (1+t) by lia. lia. }
 destruct (late_slot o mm bs Lf g n Fb h j t w Rr (pairBase ka o k+10) c K7 ltac:(unfold t;clear;lia) I1 F Fn A4 X Ei N V1 Ex Price Cp Mb (Win Ex2) Sl) as (dst & Run & End & Tu & Ser).
 exists dst. split;[exact Run|]. split;[|exact (conj End (conj Tu (conj Ser (conj A4 (conj X (conj N Ex2))))))].
 clear - K K7 C A One Bound.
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
     { pose proof (lin3e93_sweep.p4_eq (upperP ka)) as Yp. pose proof (Z.pow_pos_nonneg 4 (Z.of_nat (upperP ka)) ltac:(lia) ltac:(lia)) as Yq0. unfold w,lowerGap. unfold w,lowerGap in Bound. lia. }
     rewrite Ew,Z.mod_add by lia. exact T3. }
 destruct Gs as ((G1 & G2) & G3). rewrite <-!lin3e93_sweep.p4_eq in Uq. unfold lin3xv3_num.gapSizeR. split;[|exact G3]. split;[|exact G2].
 assert (Sq:(0<=lin3e93_sweep.p4 (PK ka)*lin3e93_sweep.p4 (PK ka))%Z) by (apply Z.square_nonneg). lia.
Qed.
Theorem two_fall_line o mm bs Lf g n Fb Q (Rr:list run) c :
 let ka:=level n in let k:=pairsO o Q in
 let j:=nextEight (indexO o Q+8) in let d:=twoExtra (S (S (countO o Q))) in
 let h:=S k in let a:=trailIndexO ka o h in let t:=S d in let T:=tokJ ka (j+2) (t+2) in
 7<=ka -> prepared o n Q -> stopSpec ka j d CrossTwo ->
 (60*Yq ka (j+2) (2+t)<13*2^pK ka)%Z -> S mm<=PK ka -> (expOK (j+2) (t+2) -> lin3xw6_chain.headOK ka T (firstn (S mm) (lin3e17_val.dtsN (PK ka))) bs Lf g) ->
 lin3i39_tail.beforeShiftO o n Fb Q (lin3b2_rle.den Rr 0inf) c ->
 exists dst w,c -[tm]->+ dst /\ lin3xv3_num.gapSizeR ka w /\
  tailAtO o n (lin3e96_ind.Lres (S n) Fb) (S h) (a+2) t (L6K ka) (fallObjE ka T bs Lf g [] (lin3xw6_site.shortTrainN ka (S mm) w Rr)) dst /\
  turnsLeftO o (S n) h=S (turnsLeftO o (S n) (S h)) /\
  seriesL ka t (tailSeedO o (S n)+1) (turnsLeftO o (S n) h) (trlO ka (i0K ka+(a+2-2)) t (L6K ka) [] (finalPlanO o n (S h))) /\
  4<=a /\ firstIndex o h=i0K ka+a /\ 2*S h+4<=cntA (S n) o /\ expOK (j+2) (t+2).
Proof.
 intros ka k j d h a t T K7 (L & Count & Room2 & F) Test Lo Mb Win Bs.
 destruct (lin3v20_cross2.cross_shift o n Fb Q Rr c L Count F (proj1 Test) Bs) as (c0 & Run & (A & s & x & C & Bound & Sl)).
 destruct (two_fallO o mm bs Lf g n Fb Q Rr s x c0 K7 L Room2 F Test Lo Mb Win C A Bound Sl) as (dst & Run2 & Q0).
 exists dst. eexists. split;[exact (progress_evstep_trans _ _ _ _ Run Run2)|exact Q0].
Qed.
Theorem two_fall_pair mm bs Lf g n q rear c :
 let ka:=level n in let k:=18+4*q in let j:=20+8*(q+2) in let d:=3+2*(q+2) in
 let h:=19+4*q in let a:=trailIndexO ka false h in let t:=S d in let T:=tokJ ka (j+2) (t+2) in
 7<=ka -> q=lin3e699_guard.lastTurn ka -> stopSpec ka j d CrossTwo ->
 (60*Yq ka (j+2) (2+t)<13*2^pK ka)%Z -> S mm<=PK ka -> (expOK (j+2) (t+2) -> lin3xw6_chain.headOK ka T (firstn (S mm) (lin3e17_val.dtsN (PK ka))) bs Lf g) ->
 lin3e787_pair.pairSite n q rear CrossTwo c ->
 exists dst w,c -[tm]->* dst /\ lin3xv3_num.gapSizeR ka w /\
  tailAtO false n (lin3e96_ind.Lres (S n) (lin3e91_chain.Fb1R (S n))) (S h) (a+2) t (L6K ka) (fallObjE ka T bs Lf g [] (lin3xw6_site.shortTrainN ka (S mm) w (lin3e20_zone.trailRuns (lin3e712_rest.previousGaps ka q) rear))) dst /\
  turnsLeftO false (S n) h=S (turnsLeftO false (S n) (S h)) /\
  seriesL ka t (tailSeedO false (S n)+1) (turnsLeftO false (S n) h) (trlO ka (i0K ka+(a+2-2)) t (L6K ka) [] (finalPlanO false n (S h))) /\
  4<=a /\ firstIndex false h=i0K ka+a /\ 2*S h+4<=cntA (S n) false /\ expOK (j+2) (t+2).
Proof.
 intros ka k j d h a t T K7 Eq Test Lo Mb Win (A & s & x & C & Bound & After). fold ka in A,C,Bound,After.
 pose proof (lin3e700_space.room_to_cross n K7) as Room. fold ka in Room. rewrite <-Eq in Room.
 pose proof (lin3f01_site.last_room n K7) as Cnt. fold ka in Cnt. rewrite <-Eq in Cnt.
 destruct (lin3f01_site.turn_facts n q Room) as (K & J & _ & _ & F & _). fold ka in K,J,F.
 pose proof (proj1 Room) as L. fold ka in L.
 cbv beta iota zeta delta [lin3e787_after.afterFirst] in After. fold ka in After.
 assert (Ej:nextEight (indexO false q+8)=j) by (unfold nextEight,indexO,j;cbn [origin];lia).
 assert (Ed:twoExtra (S (S (countO false q)))=d) by (unfold twoExtra,countO,d;cbn [origin];lia).
 assert (Ej2:firstIndex false (18+4*q)=j) by (unfold j,firstIndex;cbn [origin];lia).
 pose proof (two_fallO false mm bs Lf g n (lin3e91_chain.Fb1R (S n)) q (lin3e20_zone.trailRuns (lin3e712_rest.previousGaps ka q) rear) s x c) as W.
 cbv zeta in W. fold ka in W. rewrite Ej,Ed in W. change (S (pairsO false q)) with h in W. change (pairsO false q) with (18+4*q) in W. rewrite Ej2 in Bound,After.
 destruct (W K7 ltac:(exact L) Cnt F Test Lo Mb Win C A Bound After) as (dst & Q0). exists dst. eexists. exact Q0.
Qed.
(* CrossFour as the instance *)
Theorem four_fallO_again o mm bs Lf g n Fb Q Rr c :
 let ka:=level n in let k:=pairsO o Q in
 let j:=nextEight (indexO o Q+8) in let d:=twoExtra (S (S (countO o Q))) in
 let h:=S (S (S k)) in let a:=trailIndexO ka o h in let t:=S (S d) in let T:=tokJ ka (j+6) (t+2) in
 7<=ka -> prepared o n Q -> stopSpec ka j d CrossFour ->
 (60*Yq ka (j+6) (2+t)<13*2^pK ka)%Z -> S mm<=PK ka -> (expOK (j+6) (t+2) -> lin3xw6_chain.headOK ka T (firstn (S mm) (lin3e17_val.dtsN (PK ka))) bs Lf g) ->
 lin3i39_tail.beforeShiftO o n Fb Q (lin3b2_rle.den Rr 0inf) c ->
 exists dst cr w,c -[tm]->+ dst /\ lin3f15_child.rearPrice ka cr /\ lin3e105_skel.rN (N.of_nat cr-lin3e51_wakef.bneed (2*PK ka+3))=3 /\ lin3xv3_num.gapSizeR ka w /\
  tailAtO o n (lin3e96_ind.Lres (S n) Fb) (S h) (a+2) t (L6K ka) (fallObjE ka T bs Lf g [] (lin3xw6_site.shortTrainN ka (S mm) w (lin3f01_enter.olderRuns ka cr Rr))) dst /\
  turnsLeftO o (S n) h=S (turnsLeftO o (S n) (S h)) /\
  seriesL ka t (tailSeedO o (S n)+1) (turnsLeftO o (S n) h) (trlO ka (i0K ka+(a+2-2)) t (L6K ka) [] (finalPlanO o n (S h))) /\
  4<=a /\ firstIndex o h=i0K ka+a /\ 2*S h+4<=cntA (S n) o /\ expOK (j+6) (t+2).
Proof.
 intros ka k j d h a t T K7 Pr Test Lo Mb Win Bs. pose proof Pr as (_ & _ & Room2 & F). fold ka k in F. fold k in Room2.
 destruct (lin3ya9_site.four_slot o n Fb Q Rr c K7 Pr Test Bs) as (cr & mid & Run1 & RP & RN & Sl & Lg & I1 & A4 & X & Ej & Fn & Gs).
 fold ka k j d in RP,RN,Sl,Lg,I1,A4,X,Ej,Fn,Gs. fold h in Sl,I1,A4,X,Ej,Fn. fold a in A4,X,Ej,Fn. fold t in Sl.
 assert (K:3<=ka) by (clear - K7;lia). pose proof (four_valid _ _ _ Lg) as V. unfold largeExp in Lg.
 set (w:=lin3e222_pair.produced ka j d) in *.
 assert (Tt:1<=t) by (unfold t;clear;lia).
 assert (V1:valOKh ka (i0K ka+(a-2)) (t+1)) by (rewrite Ej;unfold t;replace (S (S d)+1) with (2+S d) by lia;apply V;lia).
 assert (Ex2:expOK (j+6) (t+2)) by (unfold expOK,t;lia).
 assert (Ex:expOK (i0K ka+(a-2)) (2+t)) by (rewrite Ej;unfold expOK in *;lia).
 pose proof Test as (_ & _ & _ & Bad).
 assert (Mp:(0<2^pK ka)%Z) by (apply Z.pow_pos_nonneg;unfold pK;lia).
 assert (Y4:forall y,(0<=lin3e134_tok.expZ (j+4) y)%Z -> Yq ka (j+6) y=(256*Yq ka (j+4) y)%Z).
 { intros y Hy. replace (j+6) with (j+4+2) by lia. rewrite (lin3e134_tok.Yq_i2 ka K) by (unfold lin3e134_tok.expZ in *;lia). lia. }
 assert (Price:(2^pK ka<=1280*Yq ka (i0K ka+(a-2)) (2+t))%Z).
 { apply (lin3f01_enter.cross_fail ka (i0K ka+(a-2)) t K);[|exact Ex|].
   - rewrite Ej. replace (j+4+2) with (j+6) by lia. unfold t. apply V. lia.
   - rewrite Ej. replace (j+4+2) with (j+6) by lia. exact Bad. }
 pose proof (lin3e134_tok.Yq_j1 ka K (j+6) (1+t) ltac:(lia) ltac:(unfold lin3e134_tok.expZ,expOK in *;lia)) as B1.
 assert (Cp:(capK ka<=tokJ ka (i0K ka+(a-2)+2) (t+1))%Z).
 { rewrite Ej. replace (j+4+2) with (j+6) by lia.
   apply (proj2 (lin3e134_tok.cross_Y ka K (j+6) (t+1) ltac:(lia) ltac:(unfold lin3e134_tok.expZ,expOK in *;lia))).
   replace (2+t) with (S (1+t)) in Lo by lia. replace (t+1) with (1+t) by lia.
   pose proof (Y4 (2+t) ltac:(unfold lin3e134_tok.expZ,expOK in *;lia)) as Y5. rewrite Ej in Price. replace (S (1+t)) with (2+t) in * by lia. lia. }
 assert (Wn:lin3xw6_chain.headOK ka (tokJ ka (i0K ka+(a-2)+2) (t+2)) (firstn (S mm) (lin3e17_val.dtsN (PK ka))) bs Lf g) by (rewrite Ej;replace (j+4+2) with (j+6) by lia;exact (Win Ex2)).
 assert (N:2*S h+4<=cntA (S n) o) by (unfold h;clear - Room2;lia).
 rewrite Ej in Ex,Price,Cp,Wn,V1. replace (j+4+2) with (j+6) in Cp,Wn by lia.
 destruct (late_slot o mm bs Lf g n Fb h (j+4) t w (lin3f01_enter.olderRuns ka cr Rr) (pairBase ka o k+10) mid K7 Tt I1 F Fn A4 X Ej N V1 Ex Price ltac:(fold ka;replace (j+4+2) with (j+6) by lia;exact Cp) Mb ltac:(fold ka;replace (j+4+2) with (j+6) by lia;exact Wn) Sl) as (dst & Run & End & Tu & Ser).
 fold ka in End,Ser. replace (j+4+2) with (j+6) in End by lia. fold T in End.
 exists dst,cr,w. split;[exact (progress_evstep_trans _ _ _ _ Run1 Run)|]. split;[exact RP|]. split;[exact RN|]. split;[exact Gs|]. split;[exact End|]. split;[exact Tu|]. split;[exact Ser|].
 split;[exact A4|]. split;[exact X|]. split;[exact N|exact Ex2].
Qed.
Goal True. pose proof four_fallO_again as X. pose proof lin3ya9_ltrail.four_fallO as Y. let a:=type of X in let b:=type of Y in constr_eq a b. exact I. Qed.
