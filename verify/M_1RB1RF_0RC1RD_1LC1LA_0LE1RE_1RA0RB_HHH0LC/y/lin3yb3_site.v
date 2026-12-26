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
From L3 Require lin3xw6c_cross lin3xw6c_site lin3xw6c_band lin3yb2_site lin3xv3_cross lin3xu9_two.
(* lin3yb3_site: THE UPPER BAND 75/16 < R <= 5 OF CROSSTWO AND CROSSFOUR, FROM THE SITE TO THE TRAIL BEHIND THE CASCADE, any origin of the pairs, any rear.
   gap_two      : the closing gap of CrossTwo is payable (lin3xv3_num.gapSizeR).
   two_tailH    : CrossTwo from the slot behind the crossing (lin3xw6c_cross.cross_tailA at pair k+1, index two on, rear = the older rows);  two_lineH from the line's shift;  two_pairH from the pair site of the three other routes.
   four_dropsH  : CrossFour from the shift (pair k+3, index six on, rear = the older word); lin3ya9_site.four_dropsO is the case 19208 Y <= 4091 * 2^pK.
   Same shape of conclusion in all: markers vs, gap g, word, rear (dropsRearR), and the facts the reading asks for.  No register, no level cap, no number width. *)
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Notation prepared o n Q := (first_dateO o (level n)<=Q /\ 2*pairsO o (S Q)<=cntA (S n) o /\ 2*pairsO o Q+12<=cntA (S n) o /\ lin3e36_resK.fitsK (level n) (pairBase (level n) o (pairsO o Q)+10)).
Lemma gap_two ka i0 t0 j d s x : 3<=ka -> lin3e221_blocks.enables ka j d -> j=nextEight i0 -> d=twoExtra t0 -> lin3e224_rear.carryData ka i0 t0 s x -> lin3e223_cycle.gates ka i0 t0 ->
 (2*lin3e93_sweep.p4 (upperP ka)<=Z.of_nat (lowerGap ka j d (bigToken s x)))%Z -> lin3xv3_num.gapSizeR ka (lowerGap ka j d (bigToken s x)).
Proof.
 intros K One -> -> C A Bound. set (j:=nextEight i0) in *. set (d:=twoExtra t0) in *. set (w:=lowerGap ka j d (bigToken s x)) in *.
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
Local Notation twoOut o n Fb Q Rr c gt := (let ka:=level n in let k:=pairsO o Q in
 let j:=nextEight (indexO o Q+8) in let d:=twoExtra (S (S (countO o Q))) in
 let h:=S (S k) in let a:=trailIndexO ka o h in let t:=S d in
 exists vs g p rest Rt dst,gt c dst /\
  lin3xv3_num.dropsRearR ka vs g p rest Rt Rr /\
  4<=a /\ firstIndex o h=i0K ka+a /\ 2*h+4<=cntA (S n) o /\ i0K ka+(a-2)=j+2 /\ expOK (i0K ka+(a-2)) (2+t) /\ (2^pK ka<=5*Yq ka (i0K ka+(a-2)) (2+t))%Z /\ (capK ka<=tokJ ka (i0K ka+(a-2)) (t+1))%Z /\
  tailAtO o n (lin3e96_ind.Lres (S n) Fb) h a t (L6K ka) (lin3e20_zone.trailRuns (vs++[g]) Rt) dst).
Theorem two_tailH o n Fb Q (Rr:list lin3b2_rle.run) s x c :
 let ka:=level n in let k:=pairsO o Q in
 let j:=nextEight (indexO o Q+8) in let d:=twoExtra (S (S (countO o Q))) in let w:=lowerGap ka j d (bigToken s x) in
 7<=ka -> first_dateO o ka<=Q -> 2*k+12<=cntA (S n) o -> lin3e36_resK.fitsK ka (pairBase ka o k+10) -> stopSpec ka j d CrossTwo ->
 (75*Yq ka (j+2) (2+S d)<16*2^pK ka)%Z ->
 lin3e224_rear.carryData ka (indexO o Q+8) (S (S (countO o Q))) s x -> lin3e223_cycle.gates ka (indexO o Q+8) (S (S (countO o Q))) -> (2*lin3e93_sweep.p4 (upperP ka)<=Z.of_nat w)%Z ->
 slot n o (S k) (S d) (Placed w) (lin3e96_ind.Lres (S n) Fb) (lin3b2_rle.den Rr 0inf) c ->
 twoOut o n Fb Q Rr c (fun a b=>a -[tm]->+ b).
Proof.
 intros ka k j d w K7 L Room2 F (One & Bad) Band C A Bound Sl. cbv zeta. fold ka k j d. set (h:=S (S k)). set (a:=trailIndexO ka o h). set (t:=S d).
 assert (K:3<=ka) by (clear - K7;lia). assert (Og:origin o<=1) by (destruct o;cbn [origin];lia).
 assert (Lg:lin3e224_class.largeExp ka j d).
 { pose proof L as L'. apply correct_dateO in L'. unfold lin3e224_class.largeExp,j,d,nextEight,twoExtra,indexO,countO. lia. }
 pose proof (lin3e308_test.four_valid _ _ _ Lg) as V. unfold lin3e224_class.largeExp in Lg.
 set (a1:=trailIndexO ka o (S k)).
 assert (Fa:i0K ka+4<=firstIndex o (S k) /\ i0K ka+(a1-2)=j /\ i0K ka+(a-2)=j+2 /\ a1+1<=pairBase ka o k+10 /\ 3<=t).
 { pose proof L as L'. apply correct_dateO in L'. unfold a1,a,trailIndexO,pairBase,h,firstIndex,k,pairsO,j,nextEight,indexO,i0K,t,d,twoExtra.
   pose proof (Nat.Div0.mul_div_le ka 2). lia. }
 destruct Fa as (I1 & E1 & E2 & Fn & T3).
 assert (Mp:(0<2^pK ka)%Z) by (apply Z.pow_pos_nonneg;unfold pK;lia).
 assert (N:2*h+4<=cntA (S n) o) by (unfold h;clear - Room2;lia).
 assert (Ex2:expOK (j+2) (2+t)) by (unfold expOK,t;lia).
 assert (V1:valOKh ka (i0K ka+(a1-2)) (t+1)) by (rewrite E1;unfold t;replace (S d+1) with (2+d) by lia;apply V;lia).
 assert (V2:valOKh ka (i0K ka+(a-2)) (t+2)) by (rewrite E2;unfold t;replace (S d+2) with (2+S d) by lia;apply V;lia).
 assert (P5:(2^pK ka<=5*Yq ka (j+2) (2+t))%Z).
 { pose proof (lin3e787_stop.crossing_amount ka (j+2) t K (V (j+2) t ltac:(unfold t;lia))) as Cr. unfold lin3e308_gate.amount in Cr.
   destruct (Z_lt_le_dec (5*Yq ka (j+2) (2+t)) (2^pK ka)) as [H|H];[exfalso;exact (Bad (proj2 Cr H))|exact H]. }
 pose proof (lin3e134_tok.Yq_j1 ka K (j+2) (1+t) ltac:(lia) ltac:(unfold lin3e134_tok.expZ,expOK in *;lia)) as B1.
 assert (Cp:(capK ka<=tokJ ka (j+2) (t+1))%Z).
 { apply (proj2 (lin3e134_tok.cross_Y ka K (j+2) (t+1) ltac:(lia) ltac:(unfold lin3e134_tok.expZ,expOK in *;lia))).
   change (2+S d) with (S (1+t)) in Band. replace (t+1) with (1+t) by lia. lia. }
 pose proof (gap_two ka _ _ j d s x K One eq_refl eq_refl C A Bound) as Gs. fold w in Gs.
 rewrite <-E2 in Ex2,P5,Cp. fold t in Band. rewrite <-E2 in Band.
 destruct (lin3xw6c_cross.cross_tailA o n Fb (S k) t w Rr c (pairBase ka o k+10) I1 F Fn T3 N V1 V2 Ex2 Band P5 Cp Gs Sl) as (vs & g & p & rest & Rt & dst & Run & _ & Rear & A4 & X & At).
 exists vs,g,p,rest,Rt,dst. split;[exact Run|]. split;[exact Rear|]. split;[exact A4|]. split;[exact X|]. split;[exact N|]. split;[exact E2|]. split;[exact Ex2|]. split;[exact P5|]. split;[exact Cp|exact At].
Qed.
Theorem two_lineH o n Fb Q (Rr:list lin3b2_rle.run) c :
 let ka:=level n in let j:=nextEight (indexO o Q+8) in let d:=twoExtra (S (S (countO o Q))) in
 7<=ka -> prepared o n Q -> stopSpec ka j d CrossTwo -> (75*Yq ka (j+2) (2+S d)<16*2^pK ka)%Z ->
 lin3i39_tail.beforeShiftO o n Fb Q (lin3b2_rle.den Rr 0inf) c -> twoOut o n Fb Q Rr c (fun a b=>a -[tm]->+ b).
Proof.
 intros ka j d K7 (L & Count & Room2 & F) Test Band Bs.
 destruct (lin3v20_cross2.cross_shift o n Fb Q Rr c L Count F (proj1 Test) Bs) as (c0 & Run & (A & s & x & C & Bound & Sl)).
 destruct (two_tailH o n Fb Q Rr s x c0 K7 L Room2 F Test Band C A Bound Sl) as (vs & g & p & rest & Rt & dst & Run2 & Q0).
 exists vs,g,p,rest,Rt,dst. split;[exact (progress_trans _ _ _ _ Run Run2)|exact Q0].
Qed.
Theorem two_pairH n q rear c :
 let ka:=level n in let j:=20+8*(q+2) in let d:=3+2*(q+2) in let h:=20+4*q in let a:=trailIndexO ka false h in let t:=S d in
 7<=ka -> q=lin3e699_guard.lastTurn ka -> stopSpec ka j d CrossTwo -> (75*Yq ka (j+2) (2+t)<16*2^pK ka)%Z ->
 lin3e787_pair.pairSite n q rear CrossTwo c ->
 exists vs g p rest Rt dst,c -[tm]->+ dst /\
  lin3xv3_num.dropsRearR ka vs g p rest Rt (lin3e20_zone.trailRuns (lin3e712_rest.previousGaps ka q) rear) /\
  4<=a /\ firstIndex false h=i0K ka+a /\ 2*h+4<=cntA (S n) false /\ i0K ka+(a-2)=j+2 /\ expOK (i0K ka+(a-2)) (2+t) /\ (2^pK ka<=5*Yq ka (i0K ka+(a-2)) (2+t))%Z /\ (capK ka<=tokJ ka (i0K ka+(a-2)) (t+1))%Z /\
  tailAtO false n (lin3e96_ind.Lres (S n) (lin3e91_chain.Fb1R (S n))) h a t (L6K ka) (lin3e20_zone.trailRuns (vs++[g]) Rt) dst.
Proof.
 intros ka j d h a t K7 Eq Test Band (A & s & x & C & Bound & After). fold ka in A,C,Bound,After.
 pose proof (lin3e700_space.room_to_cross n K7) as Room. fold ka in Room. rewrite <-Eq in Room.
 pose proof (lin3f01_site.last_room n K7) as Cnt. fold ka in Cnt. rewrite <-Eq in Cnt.
 destruct (lin3f01_site.turn_facts n q Room) as (K & J & _ & _ & F & _). fold ka in K,J,F.
 pose proof (proj1 Room) as L. fold ka in L.
 cbv beta iota zeta delta [lin3e787_after.afterFirst] in After. fold ka in After.
 assert (Ej:nextEight (indexO false q+8)=j) by (unfold nextEight,indexO,j;cbn [origin];lia).
 assert (Ed:twoExtra (S (S (countO false q)))=d) by (unfold twoExtra,countO,d;cbn [origin];lia).
 assert (Ej2:firstIndex false (18+4*q)=j) by (unfold j,firstIndex;cbn [origin];lia).
 pose proof (two_tailH false n (lin3e91_chain.Fb1R (S n)) q (lin3e20_zone.trailRuns (lin3e712_rest.previousGaps ka q) rear) s x c) as W.
 cbv zeta in W. fold ka in W. rewrite Ej,Ed in W. change (S (S (pairsO false q))) with h in W. change (pairsO false q) with (18+4*q) in W. rewrite Ej2 in Bound,After.
 exact (W K7 ltac:(exact L) Cnt F Test Band C A Bound After).
Qed.
Theorem four_dropsH o n Fb Q Rr c :
 let ka:=level n in let k:=pairsO o Q in
 let j:=nextEight (indexO o Q+8) in let d:=twoExtra (S (S (countO o Q))) in
 let h:=S (S (S (S k))) in let a:=trailIndexO ka o h in let t:=S (S d) in
 7<=ka -> prepared o n Q -> stopSpec ka j d CrossFour ->
 (75*Yq ka (j+6) (2+t)<16*2^pK ka)%Z -> (2^pK ka<=5*Yq ka (j+6) (2+t))%Z -> lin3i39_tail.beforeShiftO o n Fb Q (lin3b2_rle.den Rr 0inf) c ->
 exists vs g p rest Rt cr dst,c -[tm]->+ dst /\
  lin3xv3_num.dropsRearR ka vs g p rest Rt (lin3f01_enter.olderRuns ka cr Rr) /\
  lin3f15_child.rearPrice ka cr /\ lin3e105_skel.rN (N.of_nat cr-lin3e51_wakef.bneed (2*PK ka+3))=3 /\
  4<=a /\ firstIndex o h=i0K ka+a /\ 2*h+4<=cntA (S n) o /\ i0K ka+(a-2)=j+6 /\ expOK (i0K ka+(a-2)) (2+t) /\ (capK ka<=tokJ ka (i0K ka+(a-2)) (t+1))%Z /\
  tailAtO o n (lin3e96_ind.Lres (S n) Fb) h a t (lin3e37_lean.L6K ka) (lin3e20_zone.trailRuns (vs++[g]) Rt) dst.
Proof.
 intros ka k j d h a t K7 Pr Test Bd1 Bd2 Bs.
 destruct (lin3ya9_site.four_slot o n Fb Q Rr c K7 Pr Test Bs) as (cr & mid & Run1 & RP & RN & Sl & Lg & I1 & A1 & X1 & E1 & Fn & Gs).
 fold ka k j d in RP,RN,Sl,Lg,I1,A1,X1,E1,Fn,Gs. set (h0:=S (S (S k))) in *. set (a1:=trailIndexO ka o h0) in *.
 destruct Pr as (_ & _ & Room2 & F). fold ka k in F. fold k in Room2.
 assert (K:3<=ka) by lia. pose proof (lin3e308_test.four_valid _ _ _ Lg) as V. unfold lin3e224_class.largeExp in Lg.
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
 destruct (lin3xw6c_cross.cross_tailA o n Fb h0 t _ (lin3f01_enter.olderRuns ka cr Rr) mid (pairBase ka o k+10) I1 F Fn1 ltac:(unfold t,d,twoExtra;lia) N V1 V2 Ex2 Bd1 Bd2 Cp Gs Sl)
  as (vs & g & p & rest & Rt & dst & Run & _ & Rear & A4 & X & At).
 exists vs. exists g. exists p. exists rest. exists Rt. exists cr. exists dst. split;[exact (progress_trans _ _ _ _ Run1 Run)|]. split;[exact Rear|]. split;[exact RP|]. split;[exact RN|]. split;[exact A4|]. split;[exact X|]. split;[exact N|]. split;[exact Ej2|]. split;[exact Ex2|]. split;[exact Cp|exact At].
Qed.
