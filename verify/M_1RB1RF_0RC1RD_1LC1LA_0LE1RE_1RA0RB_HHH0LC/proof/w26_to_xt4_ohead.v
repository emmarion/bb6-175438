(* 3 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require BB62 TM.
From L3 Require Import b2_to_e25_far2 c3_to_d28_climb e105_to_e107_skel e105_to_e707_train e110_to_h08_path e111_to_e612_bound e12_to_e17_bval
 e131_to_f44_vnil e17_to_f74_low e184_to_e227_upper e197_to_e213_contact e200_to_i39_walk e202_to_i05_turn e20_to_ex5_tie e213_to_e220_choice
 e232_to_e493_land e259_to_i38_budget e308_factor_to_test e331_pack_to_pack e33_to_e115_p10 e395_to_e761_measure e39_to_w08_pow e448_to_f23_slots
 e450_to_xi2_site e457_to_i08_pass e477_to_f03_head e499_to_e512_hit e51_to_e93_frz e56_to_e57_ev e650_to_xv4_visit e674_to_i47_put e678_to_e716_rear
 e708_to_e709_stage e708_to_x04_series e713_to_e722_cap e714_to_x04_gap e72_to_e76_stop e734_to_x03_tape e741_to_v11_wordall e742_to_v05_band
 e74_to_e196_spill e756_to_i22_rear e758_to_i03_fold e774_to_xf2_cut e775_to_xu2_fall e786_to_v10_fold e82_to_e456_cap e83_to_e89_tokj
 e84_to_e714_step e84_to_zq_form e89_to_e701_range e92_to_e509_factor f11_to_f80_f12_child f14_to_v04_gain f14_to_v07_marg f14_to_v16_word
 f15_to_w59_price f17_to_h93_rows h94_to_x28_fser i02_to_v14_face i05_to_w59_pinchs i47_to_v14_pinchs v04_band_to_bsite v14_to_v15_turn
 v16_to_xt6_lser v20_to_xm9_room v21_cthree_to_cthree.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3w26_lean.
Import lin3e42_fast lin3e221_loop lin3e699_pin lin3e699_guard lin3e37_lean lin3e134_tok lin3e220_choice lin3e308_test lin3e368_origin lin3e36_res
 lin3e92_inv lin3e83_law lin3e35_kap lin3e92_crossz lin3e224_class lin3e787_stop lin3f01_enter lin3e137_cnt lin3e700_space lin3e478_ratio lin3e478_gen
 lin3e478_seed lin3e705_end lin3f01_tight lin3f01_site.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque lin3e659_bound.wideMarker lin3e573_order.valueAt lin3e678_scale.dropScale lin3e227_upper.tollL lin3e671_law.rootDate
 lin3e669_align.rootLen lin3e594_prefix.passGaps lin3e696_room.lastRoom lin3e716_iter.rearAfter lin3e716_seed.rootSeed lin3e223_place.upperP lastTurn
 lin3e787_visit.lastRear lin3e712_rest.previousGaps lin3e786_switch.secondToll trainRuns olderRuns trailIndex lin3f01_trail.tailAt
 lin3f01_trail.headFits.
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
Hypothesis K7 : (6<=k)%nat.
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
 destruct (turns_spec m h ltac:(unfold h;(clear - N0 m q;lia))) as (U1 & Cn). fold u in U1,Cn.
 assert (Z:cntA m false=((j+2)+2+2*u+leftCount m)%nat) by (unfold firstIndex,origin in Xa;lia).
 pose proof (align_last m (j+2) u Z) as H. rewrite Em in H.
 destruct (seed_cases m) as (B & D). rewrite Em in D.
 destruct u as [|v];[lia|]. replace (S v-1)%nat with v by (clear - A4 a;lia).
 pose proof (count_above k (j+2) (S d) _ _ v B D ltac:(clear - d;lia) Ex H ltac:(change (1+S d)%nat with (2+d)%nat;rewrite Y1;(clear - A4 Edge Up a k q;lia))) as Low.
 pose proof (count_tight k (j+2) (S d) _ _ v B D Ex H ltac:(rewrite Y2;lia)) as High.
 split;[exact Low|]. unfold firstTag.
 destruct (all_schedules k (tailOffset m) (tailSeed m) v B D) as (_ & (X0 & _) & _).
 apply tag_lean;[|exact X0].
 replace (firstCount k (tailOffset m) (tailSeed m) v+1)%nat with (S d) by lia.
 destruct (price_split k (j+2) (S d) (start_at k (tailOffset m)+8*Z.of_nat v) Ex ltac:(lia) X0) as (e & P & Q1 & Q2).
 apply (Z.mul_lt_mono_pos_r (2^e) _ _ P). rewrite Y2 in Q2. lia.
Qed.
End Three.
End lin3w26_lean.

Module lin3xn0_fold.
(* The fold (3 mod 4) at the stop CrossThree when the trail's head is lean (15/4 < R <= 60/13). The register passes the trail, the lean unit whose dead
   end stands in the closing gap, and the frozen word behind it. It leaves as K1 without head digit, residue 3, for both parities of the turns. *)
Import lin3e221_loop lin3r_rules lin3b2_rle lin3d25_train lin3e20_zone lin3e712_rest lin3e37_lean lin3e108_l1s lin3e137_cnt lin3e213_pair
 lin3e222_pair lin3e223_token lin3e223_cycle lin3e223_place lin3e368_origin lin3e36_res lin3e83_law lin3e35_kap lin3e700_space lin3e705_end
 lin3e91_chain lin3e787_stop lin3f01_enter lin3e699_guard lin3f01_site lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque trailIndex lin3f01_trail.headFits lin3e699_pin.measured.
Module Trail.
Import lin3e331_unit lin3e707_train lin3f10_guard lin3e213_train lin3e216_room lin3e123_tg lin3f14_child lin3f10_stage lin3e709_stage lin3e709_walk
 lin3e714_reserve lin3e707_token lin3e707_cost lin3h96_series lin3h94_fold lin3h96_walk lin3i03_meter lin3i03_walk lin3i03_fold lin3i03_lead
 lin3i39_walk lin3e17_law lin3f14_gap lin3f15_child lin3f12_gap lin3f13_dead lin3v09_site lin3v21_tight lin3v21_walk lin3e731_render lin3e136_foldv
 lin3e51_wakef lin3e93_sweep.
End Trail.
Module Exit.
Import lin3e134_tok lin3e224_rear lin3e308_test lin3e92_inv lin3e699_pin lin3e456_mar lin3f01_guard lin3i05_law lin3i08_pass lin3h94_fold
 lin3i16_three lin3i03_meter lin3i03_lead lin3i03_fold lin3e731_render lin3e136_foldv lin3e51_wakef lin3f15_child lin3e220_choice lin3v04_pass
 lin3e93_sweep.
Local Opaque previousGaps.
End Exit.
Import lin3e659_bound lin3e257_measured lin3e259_index lin3e671_law lin3e220_choice lin3e36_res lin3e504_hist lin3e716_iter.
Local Opaque wideMarker lin3e573_order.valueAt lin3e678_scale.dropScale lin3e227_upper.tollL rootDate lin3e669_align.rootLen lin3e594_prefix.passGaps
 lin3e696_room.lastRoom rearAfter lin3e716_seed.rootSeed upperP lastTurn lin3e787_visit.lastRear previousGaps lin3e786_switch.secondToll
 lin3e787_pair.pairSite lin3e787_shift.beforeShift trainRuns olderRuns lin3f01_trail.tailAt.
Definition qeTLF n : nat :=
 let k:=level n in let q:=lastTurn k in 3*PK k+10+lin3v08_fold.uT n*(PK k+3)+S (3+2*(q+2)).
Local Transparent upperP.
End lin3xn0_fold.

Module lin3xt4_ohead.
(* the CrossOne trail head is lean when R > 15/4 (R = X/y, X = 2^pK, y = measured k q; CrossOne is X <= 5 y).
   lin3w26_lean.lean_head is the same for CrossThree. The CrossOne indices are h = 18+4q, t = d = 3+2(q+2), i = j-2.  Level a variable, any route. *)
Import lin3e42_fast lin3e221_loop lin3e699_pin lin3e699_guard lin3e37_lean lin3e134_tok lin3e220_choice lin3e308_test lin3e368_origin lin3e36_res
 lin3e92_inv lin3e83_law lin3e35_kap lin3e92_crossz lin3e224_class lin3e787_stop lin3f01_enter lin3e137_cnt lin3e700_space lin3e478_ratio lin3e478_gen
 lin3e478_seed lin3e705_end lin3f01_tight lin3f01_site.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque lin3e659_bound.wideMarker lin3e573_order.valueAt lin3e678_scale.dropScale lin3e227_upper.tollL lin3e671_law.rootDate
 lin3e669_align.rootLen lin3e594_prefix.passGaps lin3e696_room.lastRoom lin3e716_iter.rearAfter lin3e716_seed.rootSeed lin3e223_place.upperP lastTurn
 lin3e787_visit.lastRear lin3e712_rest.previousGaps lin3e786_switch.secondToll trainRuns olderRuns trailIndex lin3f01_trail.tailAt
 lin3f01_trail.headFits.
Section One.
Variable n : nat.
Let k := level n.
Let q := lastTurn k.
Let j := firstIndex false (18+4*q).
Let d := (3+2*(q+2))%nat.
Hypothesis K7 : (6<=k)%nat.
Hypothesis Stop : lin3e787_stop.chooseStop k q=lin3e787_stop.CrossOne.
Lemma one_low : 2^pK k<=5*lin3e699_pin.measured k q.
Proof.
 pose proof Stop as S0. unfold lin3e787_stop.chooseStop in S0. cbv zeta in S0.
 repeat (match type of S0 with context[Z.leb ?x ?y]=>destruct (Z.leb_spec x y) end;try discriminate). lia.
Qed.
Lemma one_prices : let M:=lin3e699_pin.measured k q in
 256*Yq k (j-2) (2+d)=M /\ 256*Yq k (j-2) (2+d)=1021*Yq k (j-2) (1+d) /\
 expOK (j-2) (2+d) /\ (2<=j)%nat /\ (i0K k+(trailIndex k (18+4*q)-2)=j-2)%nat.
Proof.
 intro M.
 destruct (lin3f01_site.turn_facts n q (lin3e700_space.room_to_cross n K7)) as (K & J & E & I0 & _). fold k in K,J,E,I0.
 destruct (lin3f01_site.index_facts k (18+4*q) 0 I0) as (_ & _ & _ & Ei & _). fold j in Ei,J,I0. fold d in E.
 replace (18+4*q+0)%nat with (18+4*q)%nat in Ei by lia.
 assert (U:Yq k j (2+d)=M) by (rewrite J;exact (lin3e699_guard.meter_formula k (q+2))).
 unfold largeExp in E.
 pose proof (lin3e134_tok.Yq_i2 k K (j-2) (2+d) ltac:(unfold lin3e134_tok.expZ;lia)) as A.
 replace (j-2+2)%nat with j in A by lia.
 pose proof (lin3e134_tok.Yq_j1 k K (j-2) (1+d) ltac:(lia) ltac:(unfold lin3e134_tok.expZ;lia)) as B. change (S (1+d)) with (2+d)%nat in B.
 split;[lia|]. split;[lia|]. split;[unfold expOK;lia|]. split;lia.
Qed.
Theorem lean_head_one : 15*lin3e699_pin.measured k q<4*2^pK k -> lin3v21_three.leanHead n (18+4*q) d.
Proof.
 intro Edge. pose proof one_low as Up. destruct one_prices as (Y1 & Y2 & Ex & J2 & Ix). cbv zeta in Y1,Y2.
 pose proof (lin3f01_site.last_room n K7) as N0. fold k in N0. fold q in N0.
 destruct (lin3f01_site.turn_facts n q (lin3e700_space.room_to_cross n K7)) as (_ & _ & _ & I0 & _). fold k in I0.
 destruct (lin3f01_site.index_facts k (18+4*q) 0 I0) as (_ & A4 & Xa & _).
 replace (18+4*q+0)%nat with (18+4*q)%nat in A4,Xa by lia.
 unfold lin3v21_three.leanHead. cbv zeta. fold k.
 set (m:=S n) in *. set (h:=(18+4*q)%nat) in *. set (a:=trailIndex k h) in *. set (u:=turnsLeft m h) in *.
 set (i:=(j-2)%nat) in *.
 assert (Em:(m+3)%nat=k) by (unfold m,k,level;lia).
 destruct (turns_spec m h ltac:(unfold h;lia)) as (U1 & Cn). fold u in U1,Cn.
 assert (Z:cntA m false=(i+2+2*u+leftCount m)%nat) by (unfold i,j,firstIndex,origin in *;lia).
 pose proof (align_last m i u Z) as H. rewrite Em in H.
 destruct (seed_cases m) as (B & D). rewrite Em in D.
 destruct u as [|v];[lia|]. replace (S v-1)%nat with v by lia.
 pose proof (lin3w26_lean.count_above k i d _ _ v B D ltac:(unfold d;lia) Ex H ltac:(lia)) as Low.
 pose proof (count_tight k i d _ _ v B D Ex H ltac:(lia)) as High.
 split;[exact Low|]. unfold firstTag.
 destruct (all_schedules k (tailOffset m) (tailSeed m) v B D) as (_ & (X0 & _) & _).
 apply lin3w26_lean.tag_lean;[|exact X0].
 replace (firstCount k (tailOffset m) (tailSeed m) v+1)%nat with d by lia.
 destruct (lin3w26_lean.price_split k i d (start_at k (tailOffset m)+8*Z.of_nat v) Ex ltac:(lia) X0) as (e & P & Q1 & Q2).
 apply (Z.mul_lt_mono_pos_r (2^e) _ _ P). lia.
Qed.
End One.
End lin3xt4_ohead.
