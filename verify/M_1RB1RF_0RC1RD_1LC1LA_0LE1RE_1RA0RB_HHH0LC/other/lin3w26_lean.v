From L3 Require lin3e123_chk lin3e134_fast lin3e134_tok lin3e137_cnt lin3e220_choice lin3e220_merge lin3e221_loop lin3e224_class lin3e308_test lin3e35_kap lin3e368_origin lin3e36_res lin3e37_lean lin3e42_fast lin3e478_gen lin3e478_ratio lin3e478_seed lin3e699_guard lin3e699_pin lin3e700_space lin3e705_end lin3e707_token lin3e722_cap lin3e787_stop lin3e83_law lin3e92_crossz lin3e92_inv lin3f01_enter lin3f01_site lin3f01_tight lin3v04_gain lin3v09_head lin3v09_site lin3v21_cthree lin3v21_three lin3w02_s16gen lin3w24_room.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e659_bound.wideMarker lin3e573_order.valueAt lin3e678_scale.dropScale lin3e227_upper.tollL.
From L3 Require Import lin3e221_loop.
Local Open Scope nat_scope.
Local Opaque lin3e671_law.rootDate.
Local Open Scope nat_scope.
Local Opaque lin3e669_align.rootLen lin3e594_prefix.passGaps.
From L3 Require Import lin3e699_guard lin3e699_pin lin3e700_space.
Local Open Scope nat_scope.
Local Opaque lin3e696_room.lastRoom lastTurn lin3e716_iter.rearAfter lin3e716_seed.rootSeed.
From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require Import lin3e42_fast lin3e221_loop.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e35_kap.
Import ListNotations.
From L3 Require Import lin3e699_pin lin3e700_space.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e223_place.upperP.
From L3 Require Import lin3e699_guard.
Local Open Scope nat_scope.
Local Opaque lastTurn lin3e787_visit.lastRear lin3e712_rest.previousGaps.
From L3 Require Import lin3e787_stop.
Local Open Scope nat_scope.
Local Opaque lin3e786_switch.secondToll lin3e787_pair.pairSite lin3e787_shift.beforeShift.
From L3 Require Import lin3e37_lean lin3e134_tok lin3e137_cnt lin3e220_choice lin3e308_test lin3e368_origin lin3e36_res lin3e92_inv lin3e83_law lin3e35_kap lin3e700_space lin3e705_end lin3e92_crossz lin3e224_class lin3e787_stop lin3f01_tight lin3f01_enter.
Local Open Scope nat_scope.
Local Transparent lin3e787_pair.pairSite lin3e787_shift.beforeShift.
Local Opaque trainRuns olderRuns trailIndex lin3f01_trail.tailAt lin3f01_trail.headFits.
From L3 Require Import lin3e137_cnt lin3e700_space lin3e478_ratio lin3e478_gen lin3e478_seed lin3e705_end lin3f01_tight lin3f01_site.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Lemma price_split k i t x : expOK i (2+t) -> x+8=pK k+6-4*Z.of_nat i -> 0<=x ->
 exists e,0<2^e /\ 2^pK k=256*(limit x t*2^e) /\ 5*Yq k i (2+t)=price (cqK k) t*2^e.
Proof.
 intros E X Z0. set (e:=4*Z.of_nat i-6-8*Z.of_nat (2+t-2)). exists e.
 assert (P:0<=e) by (unfold e,expOK in *;lia).
 split;[apply Z.pow_pos_nonneg;lia|]. split.
 - unfold limit. rewrite <-Z.pow_add_r by lia. change 256 with (2^8). rewrite <-Z.pow_add_r by lia. f_equal. unfold e. lia.
 - unfold Yq,price. rewrite p2_pow. fold e. replace (Z.of_nat (2+t-2)) with (Z.of_nat t) by lia. ring.
Qed.
Lemma count_above k i t y a v :
 (1<=a<8)%nat -> bracket (cqK k) (start_at k y) a -> (1<=t)%nat -> expOK i (2+t) ->
 start_at k y+8*Z.of_nat (S v)=pK k+6-4*Z.of_nat i -> 1280*Yq k i (1+t)<2^pK k -> (t<firstCount k y a v+2)%nat.
Proof.
 intros A B T1 E X D.
 destruct (all_schedules k y a v A B) as (_ & (H & _ & U) & _).
 assert (E1:expOK i (2+(t-1))) by (unfold expOK in *;lia).
 destruct (price_split k i (t-1) (start_at k y+8*Z.of_nat v) E1 ltac:(lia) H) as (e & P & Q1 & Q2).
 replace (2+(t-1))%nat with (1+t)%nat in Q2 by lia.
 set (x:=start_at k y+8*Z.of_nat v) in *. unfold firstCount. set (m:=final_count (cqK k) (start_at k y) a v) in *.
 assert (L:price (cqK k) (t-1)<limit x (t-1)).
 { apply (Z.mul_lt_mono_pos_r (2^e) _ _ P). lia. }
 destruct (le_lt_dec (m+2) t) as [J|J];[exfalso|exact J].
 pose proof (below_price _ _ (m+1) (t-1) H ltac:(lia) L) as F.
 rewrite lift_limit,lift_price in F by exact H. change (1021^Z.of_nat 1) with 1021 in F. change (256^Z.of_nat 1) with 256 in F.
 clear - F U. lia.
Qed.
Lemma tag_lean c p x m : 3*price c (m+1)<4*limit x (m+1) -> 0<=x -> tag c p x m<>None.
Proof.
 intros H X. unfold tag,lin3e134_fast.vSW.
 replace (p2 (x+8*Z.of_nat (m+1)+2)) with (4*limit x (m+1)).
 2:{ rewrite p2_pow. unfold limit. replace (x+8*Z.of_nat (m+1)+2) with (2+(x+8*Z.of_nat (m+1))) by lia.
     rewrite (Z.pow_add_r 2 2) by lia. reflexivity. }
 replace (22185*c*(1021*1021^Z.of_nat m)) with (3*price c (m+1)).
 2:{ unfold price. rewrite Nat2Z.inj_add,Z.pow_add_r by lia. change (1021^Z.of_nat 1) with 1021. ring. }
 destruct (Z.leb_spec (4*limit x (m+1)) (3*price c (m+1)));[lia|discriminate].
Qed.
Section Three.
Variable n : nat.
Let k := level n.
Let q := lastTurn k.
Let j := firstIndex false (18+4*q).
Let d := (3+2*(q+2))%nat.
Hypothesis K7 : (7<=k)%nat.
Hypothesis Stop : lin3e787_stop.chooseStop k q=lin3e787_stop.CrossThree.
Lemma three_low : 160*1021*lin3e699_pin.measured k q<2^pK k<=5*256*1021*lin3e699_pin.measured k q.
Proof.
 pose proof Stop as S0. unfold lin3e787_stop.chooseStop in S0. cbv zeta in S0.
 repeat (match type of S0 with context[Z.leb ?x ?y]=>destruct (Z.leb_spec x y) end;try discriminate). lia.
Qed.
Lemma three_prices : let M:=lin3e699_pin.measured k q in
 Yq k (j+2) (2+d)=256*M /\ Yq k (j+2) (2+S d)=1021*M /\ Yq k (j+4) (2+S d)=256*1021*M /\
 expOK (j+2) (2+S d) /\ valOKh k (j+2) (2+S d) /\ (trailIndex k (18+4*q+2)-2+i0K k=j+2)%nat.
Proof.
 intro M.
 destruct (lin3f01_site.turn_facts n q (lin3e700_space.room_to_cross n K7)) as (K & J & E & I0 & _). fold k in K,J,E,I0.
 destruct (lin3f01_site.index_facts k (18+4*q) 2 I0) as (_ & _ & _ & Ei & _). fold j in Ei,J,I0. fold d in E.
 pose proof (lin3e308_test.four_valid _ _ _ E) as V.
 assert (U:Yq k j (2+d)=M) by (rewrite J;exact (lin3e699_guard.meter_formula k (q+2))).
 unfold largeExp in E.
 assert (I2:forall i c,(0<=lin3e134_tok.expZ i c)%Z -> Yq k (i+2) c=(256*Yq k i c)%Z) by (intros i' c;apply (lin3e134_tok.Yq_i2 k K)).
 assert (J1:forall i c,(2<=c)%nat -> (0<=lin3e134_tok.expZ i (S c))%Z -> (256*Yq k i (S c)=1021*Yq k i c)%Z) by (intros i' c;apply (lin3e134_tok.Yq_j1 k K)).
 pose proof (I2 j (2+d)%nat ltac:(unfold lin3e134_tok.expZ;lia)) as A.
 pose proof (J1 (j+2)%nat (2+d)%nat ltac:(lia) ltac:(unfold lin3e134_tok.expZ;lia)) as B. change (S (2+d)) with (2+S d)%nat in B.
 pose proof (I2 (j+2)%nat (2+S d)%nat ltac:(unfold lin3e134_tok.expZ;lia)) as C. replace (j+2+2)%nat with (j+4)%nat in C by lia.
 split;[lia|]. split;[lia|]. split;[lia|]. split;[unfold expOK;lia|]. split;[apply V;lia|lia].
Qed.
Theorem lean_head : 15*256*1021*lin3e699_pin.measured k q<4*2^pK k -> lin3v21_three.leanHead n (18+4*q+2) (S d).
Proof.
 intro Edge. destruct three_low as (Lo & Up). destruct three_prices as (Y1 & Y2 & _ & Ex & _ & Ix). cbv zeta in Y1,Y2.
 pose proof (lin3f01_site.last_room n K7) as N0. fold k in N0. fold q in N0.
 destruct (lin3f01_site.turn_facts n q (lin3e700_space.room_to_cross n K7)) as (_ & _ & _ & I0 & _). fold k in I0.
 destruct (lin3f01_site.index_facts k (18+4*q) 2 I0) as (_ & A4 & Xa & _).
 unfold lin3v21_three.leanHead. cbv zeta. fold k.
 set (m:=S n) in *. set (h:=(18+4*q+2)%nat) in *. set (a:=trailIndex k h) in *. set (u:=turnsLeft m h) in *.
 assert (Em:(m+3)%nat=k) by (unfold m,k,level;lia).
 destruct (turns_spec m h ltac:(unfold h;lia)) as (U1 & Cn). fold u in U1,Cn.
 assert (Z:cntA m false=((j+2)+2+2*u+leftCount m)%nat) by (unfold firstIndex,origin in Xa;lia).
 pose proof (align_last m (j+2) u Z) as H. rewrite Em in H.
 destruct (seed_cases m) as (B & D). rewrite Em in D.
 destruct u as [|v];[lia|]. replace (S v-1)%nat with v by lia.
 pose proof (count_above k (j+2) (S d) _ _ v B D ltac:(lia) Ex H ltac:(change (1+S d)%nat with (2+d)%nat;rewrite Y1;lia)) as Low.
 pose proof (count_tight k (j+2) (S d) _ _ v B D Ex H ltac:(rewrite Y2;lia)) as High.
 split;[exact Low|]. unfold firstTag.
 destruct (all_schedules k (tailOffset m) (tailSeed m) v B D) as (_ & (X0 & _) & _).
 apply tag_lean;[|exact X0].
 replace (firstCount k (tailOffset m) (tailSeed m) v+1)%nat with (S d) by lia.
 destruct (price_split k (j+2) (S d) (start_at k (tailOffset m)+8*Z.of_nat v) Ex ltac:(lia) X0) as (e & P & Q1 & Q2).
 apply (Z.mul_lt_mono_pos_r (2^e) _ _ P). rewrite Y2 in Q2. lia.
Qed.
Lemma gap_large : (L6K k<=N.of_nat (countM k (j+2) (S (2+d))+3))%N.
Proof.
 destruct three_low as (Lo & Up). destruct three_prices as (_ & Y2 & _ & Ex & Vh & _). cbv zeta in Y2.
 assert (K:(3<=k)%nat) by lia.
 change (S (2+d)) with (2+S d)%nat.
 assert (Cap:capK k<=tokJ k (j+2) (2+S d)).
 { apply (proj2 (lin3e134_tok.cross_Y k K (j+2) (2+S d) ltac:(lia) ltac:(unfold lin3e134_tok.expZ;unfold expOK in Ex;lia))). rewrite Y2.
   pose proof (lin3w02_s16gen.measured_pos k q). lia. }
 destruct (lin3v04_gain.gain_res k (j+2) (S d) K Vh Cap) as (_ & Eg & _). cbv zeta in Eg.
 destruct (lin3e92_inv.remT_range k K (j+2) (2+S d) ltac:(lia) Ex Cap) as (A1 & _).
 assert (RA:RegA (PK k)) by exact (lin3e42_fast.regA_PL k 0 K). pose proof (lin3e722_cap.og_full _ RA) as OG. cbv zeta in OG.
 pose proof (lin3w24_room.six_value k) as Six.
 apply N2Z.inj_le. rewrite Eg. unfold lin3e220_merge.gainM.
 assert (E4:4^Z.of_nat (PK k)=16*(2^pK k*2^pK k*2^pK k*2^pK k)).
 { change 4 with (2^2) at 1. rewrite <-Z.pow_mul_r by lia. rewrite <-!Z.pow_add_r by (unfold pK;lia). change 16 with (2^4). rewrite <-Z.pow_add_r by (unfold pK;lia). f_equal. unfold PK,pK. lia. }
 rewrite E4 in *. set (b:=2^pK k*2^pK k*2^pK k*2^pK k) in *.
 assert (B0:0<b) by (unfold b;pose proof (Z.pow_pos_nonneg 2 (pK k) ltac:(lia) ltac:(unfold pK;lia));nia).
 revert OG. match goal with |- context[?o<=1024*_] => generalize o end. intros g OG. set (x:=remT k (j+2) (2+S d)) in *.
 clear - A1 OG Six B0. nia.
Qed.
Theorem lean_three : 15*256*1021*lin3e699_pin.measured k q<4*2^pK k -> 13*2^pK k<=60*256*1021*lin3e699_pin.measured k q -> lin3v21_cthree.leanBandThree n.
Proof.
 intros Edge Edge2. destruct three_low as (Lo & Up). destruct three_prices as (_ & _ & Y4 & Ex & _ & Ix). cbv zeta in Y4.
 pose proof gap_large as Gl. pose proof (lin3w02_s16gen.measured_pos k q) as Mp.
 assert (K:(3<=k)%nat) by lia.
 set (y:=Yq k (j+4) (2+S d)) in *.
 pose proof (lin3w24_room.token_form k (j+4) (2+S d) ltac:(lia)) as Tf. cbv zeta in Tf. fold y in Tf.
 pose proof (lin3w24_room.six_value k) as Six.
 destruct (lin3e707_token.large_scale k ltac:(lia)) as (Big & _).
 set (a:=2^pK k) in *.
 assert (Ap:0<pK k) by (unfold pK;lia).
 assert (Ua:0<=uK k<=a).
 { pose proof (lin3e92_crossz.uK_l k ltac:(lia)) as Q1. pose proof (lin3e92_crossz.pK_l k) as Q2. pose proof (Z.pow_gt_lin_r 2 (pK k) ltac:(lia) ltac:(lia)) as Q3. fold a in Q3. lia. }
 assert (A64:64<=a).
 { unfold a. change 64 with (2^6). apply Z.pow_le_mono_r;[lia|]. unfold pK. lia. }
 assert (Dv:5*((320*uK k+103+y)/5)<=320*uK k+103+y) by (apply Z.mul_div_le;lia).
 pose proof (lin3w24_room.room_alg a (uK k) y ((320*uK k+103+y)/5) (Z.of_N (L6K k)) A64 Ua ltac:(rewrite Y4;lia) ltac:(rewrite Y4;lia) ltac:(rewrite Y4;lia) Dv Six) as Alg.
 pose proof (Z.mul_div_le (tokJ k (j+4) (2+S d)-14) 3 ltac:(lia)) as D3.
 set (w:=(tokJ k (j+4) (2+S d)-14)/3) in *.
 assert (Fin:a*a+4*w+12<=Z.of_N (L6K k)) by (rewrite Tf in D3;clear - Alg D3;lia).
 assert (Aa:0<=a*a) by apply Z.square_nonneg.
 assert (Ei:(i0K k+(trailIndex k (18+4*q+2)-2)=j+2)%nat) by (clear - Ix;lia).
 assert (E2:(j+2+2)%nat=(j+4)%nat) by lia. assert (E3:(S d+2)%nat=(2+S d)%nat) by lia.
 unfold lin3v21_cthree.leanBandThree. cbv zeta. fold k. fold q. fold d. fold j.
 split;[|split;[exact (lean_head Edge)|]].
 - unfold lin3v09_site.roomGuard. cbv zeta. fold k. fold d. right. unfold lin3v09_head.exactRoom.
   replace (S (S (18+4*q))) with (18+4*q+2)%nat by (clear;lia). rewrite Ei,E2,E3. fold w. clear - Fin Aa. lia.
 - rewrite Ei. unfold lin3v21_three.leanGap. rewrite E2,E3. fold w.
   apply N2Z.inj_le in Gl.
   rewrite Z2N.id by (clear - Fin Aa Gl;lia).
   rewrite lin3e123_chk.p4_powz. replace (2^(2*Z.of_nat (P0K k))) with (a*a) by (unfold a;rewrite <-Z.pow_add_r by lia;f_equal;unfold pK;lia). clear - Fin Gl. lia.
Qed.
End Three.
