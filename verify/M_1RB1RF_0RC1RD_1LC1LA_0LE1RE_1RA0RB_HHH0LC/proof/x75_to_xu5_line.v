(* 6 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From Coq Require Znumtheory Zpow_facts.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_e25_far2 d28_to_d44_partial e105_to_e107_skel e105_to_e707_train e115_to_e362_gate e131_to_f44_vnil e17_to_f74_low
 e184_to_e227_upper e200_to_i39_walk e202_to_i05_turn e20_to_ex5_tie e213_to_e220_choice e227_to_e335_child e232_to_e493_land e259_to_i38_budget
 e308_factor_to_test e331_pack_to_pack e33_to_e115_p10 e36_to_e78_old e395_to_e761_measure e448_to_f23_slots e450_to_xi2_site e457_to_i08_pass
 e477_to_f03_head e499_to_e512_hit e51_to_e93_frz e703_balance_to_balance e708_to_x04_series e714_to_x04_gap e734_to_x03_tape e741_to_v11_wordall
 e74_to_e196_spill e758_to_i03_fold e83_to_e89_tokj e84_to_e714_step e84_to_zq_form e89_to_e701_range e92_to_e509_factor ex6u_to_xb1_scan
 f11_to_f80_f12_child f14_to_v07_marg f15_to_w59_price f17_to_h93_rows h92_to_x75_band h94_to_x28_fser i05_to_w59_pinchs i42_to_xy3_slot
 i47_to_v14_pinchs v16_foldg_to_modes v16_to_xt6_lser w26_to_xt4_ohead x48_to_xt6_reg xp0_to_xt6_three.
From L3 Require lin3xt4_gap.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3x75_pass.
Import lin3e221_loop lin3r_rules lin3b2_rle lin3d28_dd lin3e37_lean lin3e108_l1s lin3e137_cnt lin3e221_blocks lin3e308_test lin3e368_origin
 lin3e36_res lin3e36_resK lin3e92_inv lin3e83_law lin3e35_kap lin3e92_crossz lin3e224_class lin3f01_enter lin3e331_unit lin3f01_tight lin3e707_train
 lin3f10_guard lin3f11_walk lin3f11_trail lin3e213_train lin3e216_room lin3f14_child lin3f10_stage lin3e709_walk lin3e714_reserve lin3e707_token
 lin3e707_cost lin3e227_relay lin3e223_place lin3e20_zone lin3h05_origin lin3h94_tail lin3h94_fold lin3h96_series lin3i39_walk lin3f16_price
 lin3e704_size lin3e703_open lin3e703_balance lin3e224_rear lin3e223_cycle lin3i03_meter lin3i03_walk lin3i03_fold lin3i03_lead lin3i44_pass
 lin3v21_tight lin3v21_walk lin3x75_room lin3e93_sweep.
Local Opaque trailIndex lin3f01_trail.headFits lin3e699_pin.measured.
Local Transparent upperP.
Definition leanGap ka i t (g:N) : N := Z.to_N (Z.of_N g-4*((tokJ ka (i+2) (t+2)-14)/3)-12).
Lemma price_one o n Q :
 let ka:=level n in let m:=S n in let k:=pairsO o Q in
 let j:=nextEight (indexO o Q+8) in let d:=twoExtra (S (S (countO o Q))) in
 let a:=trailIndexO ka o k in let i:=i0K ka+(a-2) in
 first_dateO o ka<=Q -> 2*pairsO o (S Q)<=cntA m o ->
 gates ka (indexO o Q+8) (S (S (countO o Q))) -> ~enables ka j d ->
 expOK i (2+d) /\ (2^pK ka<=1280*Yq ka i (2+d))%Z.
Proof.
 intros ka m k j d a i L Count Gt Bad.
 assert (K:3<=ka) by (unfold ka,level;lia).
 assert (Og:origin o<=1) by (destruct o;cbn [origin];lia).
 destruct (next_date o Q) as (Nk & _ & _). rewrite Nk in Count. fold k in Count. unfold fourMore in Count.
 assert (Facts:4<=a /\ firstIndex o k=i0K ka+a /\ i+2=j /\ 2*d<=firstIndex o k /\ indexO o Q+8+6=i).
 { apply correct_dateO in L.
   unfold i,a,trailIndexO,pairBase,firstIndex,k,pairsO,j,nextEight,indexO,i0K,d,twoExtra,countO.
   pose proof (Nat.Div0.mul_div_le ka 2). (clear - H K L Og ka; lia). }
 destruct Facts as (A4 & X & Ei & Td & Eb).
 assert (Lg:largeExp ka j d).
 { apply correct_dateO in L. unfold largeExp,j,d,nextEight,twoExtra,indexO,countO. lia. }
 pose proof (four_valid _ _ _ Lg) as V.
 assert (Ex:expOK i (2+d)) by (unfold largeExp in Lg;unfold expOK;lia).
 assert (Price:(2^pK ka<=1280*Yq ka i (2+d))%Z).
 { apply (cross_fail ka i d K);[rewrite Ei;apply V;lia|exact Ex|rewrite Ei;exact Bad]. }
 exact (conj Ex Price).
Qed.
End lin3x75_pass.

Module lin3xt4_oser.
(* The CrossOne trail when its head is lean: the two premises on firstCount / firstTag (what lin3v21_three.leanHead says) leave only the case seriesT.
   For every level and any origin o. *)
Import lin3e221_loop lin3r_rules lin3b2_rle lin3d28_dd lin3e37_lean lin3e108_l1s lin3e137_cnt lin3e221_blocks lin3e308_test lin3e368_origin
 lin3e36_res lin3e36_resK lin3e92_inv lin3e83_law lin3e35_kap lin3e92_crossz lin3e224_class lin3f01_enter lin3e331_unit lin3f01_tight lin3e707_train
 lin3f10_guard lin3f11_walk lin3f11_trail lin3e213_train lin3e216_room lin3f14_child lin3f10_stage lin3e709_walk lin3e714_reserve lin3e707_token
 lin3e707_cost lin3e227_relay lin3e223_place lin3e20_zone lin3h05_origin lin3h94_tail lin3h94_fold lin3h96_series lin3i39_walk lin3f16_price
 lin3e704_size lin3e703_open lin3e703_balance lin3e224_rear lin3e223_cycle lin3i03_meter lin3i03_walk lin3i03_fold lin3i03_lead lin3i44_pass
 lin3v21_tight lin3v21_walk lin3x75_room lin3e93_sweep.
Local Opaque trailIndex lin3f01_trail.headFits lin3e699_pin.measured.
Local Transparent upperP.
Theorem series_one_lean o n Q g :
 let ka:=level n in let m:=S n in let k:=pairsO o Q in
 let j:=nextEight (indexO o Q+8) in let d:=twoExtra (S (S (countO o Q))) in
 let a:=trailIndexO ka o k in let u:=turnsLeftO o m k in
 let i:=i0K ka+(a-2) in
 first_dateO o ka<=Q -> 2*pairsO o (S Q)<=cntA m o ->
 gates ka (indexO o Q+8) (S (S (countO o Q))) ->
 ~enables ka j d ->
 (L6K ka<=g)%N -> (3*p4 (upperP ka)<=Z.of_N g+2)%Z ->
 d<firstCount ka (tailOffsetO o m) (tailSeedO o m) (u-1)+2 -> firstTag ka (tailOffsetO o m) (tailSeedO o m) (u-1)<>None ->
 (seriesT ka (lin3x75_pass.leanGap ka i d g) d (tailSeedO o m+1) u (trlO ka i d g [] (finalPlanO o n k)) /\ (14<tokJ ka (i+2) (d+2))%Z) /\
 1<=u /\ 2*d+2*u<=cntA m o+2 /\ i+2=j.
Proof.
 intros ka m k j d a u i L Count Gt Bad Pay Pay3 Lc1 Lt1.
 assert (K:3<=ka) by (unfold ka,level;lia).
 assert (Og:origin o<=1) by (destruct o;cbn [origin];lia).
 destruct (next_date o Q) as (Nk & _ & _). rewrite Nk in Count. fold k in Count. unfold fourMore in Count.
 assert (Facts:4<=a /\ firstIndex o k=i0K ka+a /\ i+2=j /\ 2*d<=firstIndex o k /\ indexO o Q+8+6=i).
 { apply correct_dateO in L.
   unfold i,a,trailIndexO,pairBase,firstIndex,k,pairsO,j,nextEight,indexO,i0K,d,twoExtra,countO.
   pose proof (Nat.Div0.mul_div_le ka 2). (clear - H K L Og ka; lia). }
 destruct Facts as (A4 & X & Ei & Td & Eb).
 assert (Lg:largeExp ka j d).
 { apply correct_dateO in L. unfold largeExp,j,d,nextEight,twoExtra,indexO,countO. lia. }
 pose proof (four_valid _ _ _ Lg) as V.
 assert (Ex:expOK i (2+d)) by (unfold largeExp in Lg;unfold expOK;lia).
 assert (Price:(2^pK ka<=1280*Yq ka i (2+d))%Z).
 { apply (cross_fail ka i d K);[rewrite Ei;apply V;lia|exact Ex|rewrite Ei;exact Bad]. }
 assert (N:2*k+4<=cntA m o) by (clear - Count k m; lia).
 assert (M:m+3=ka) by (unfold m,ka,level;(clear;lia)).
 destruct (turns_specO o m k N) as (U & Lc). fold u in U,Lc.
 assert (Z:cntA m o+origin o=i0K ka+a+2*u+leftCountO o m) by (unfold firstIndex in X;lia).
 pose proof (align_lastO o m i u ltac:(unfold i;(clear - A4 Z a ka m u; lia))) as H. rewrite M in H.
 destruct (seed_casesO o m) as (B & D). rewrite M in D.
 split;[|split;[exact U|split;[unfold firstIndex in *;lia|exact Ei]]].
 unfold finalPlanO. fold m ka u.
 destruct u as [|v] eqn:Eu;[lia|]. replace (S v-1) with v by (clear - A4 a;lia).
 pose proof (count_tight ka i d _ _ v B D Ex H Price) as Ct.
 assert (Exp:expOK i (d+1)) by (unfold expOK in *;(clear - A4 Eb Ex a d i;lia)).
 assert (C:(capK ka<=tokJ ka i (d+1))%Z).
 { destruct Gt as (_ & _ & _ & (En & _)). rewrite Eb in En.
   exact (proj2 (enable_down ka i _ (d+1) K En ltac:(unfold d,twoExtra;lia))). }
 try (replace (S v-1) with v in Lc1,Lt1 by (clear - A4 a;lia)).
 destruct (firstTag ka (tailOffsetO o m) (tailSeedO o m) v) as [p|] eqn:Tg.
 - unfold lin3x75_pass.leanGap.
   exact (plan_seriesT ka _ _ v i d g p K B D ltac:(clear - Ct Lc1 d ka m;lia) Tg (or_intror (room_token ka i d g K ltac:(unfold d,twoExtra;(clear;lia)) Ex Price Pay3)) H Exp Pay C).
 - exfalso. exact (Lt1 eq_refl).
Qed.
End lin3xt4_oser.

Module lin3xu5_head.
(* the trail head of a CrossOne stop is lean when 15*Yq ka j (2+d) < 4 X at the refused crossing (j,d), for either origin o of the pairs (false: pinch, fold, child; true: line).  Arithmetic of the token schedule only: no register, no margin, no reserve cap.
   Yq ka j (2+d) is measured on pinch, fold, child and measuredL on the line, so the premise is R > 15/4 (R = X/y); X <= 5*Yq is the refused crossing itself.
   leanHeadO is lin3v21_three.leanHead for either origin (equal by conversion at o = false). *)
Import lin3e221_loop lin3r_rules lin3b2_rle lin3d28_dd lin3e37_lean lin3e108_l1s lin3e137_cnt lin3e221_blocks lin3e308_test lin3e368_origin
 lin3e36_res lin3e36_resK lin3e92_inv lin3e83_law lin3e35_kap lin3e92_crossz lin3e224_class lin3f01_enter lin3e331_unit lin3f01_tight lin3e707_train
 lin3f10_guard lin3f11_walk lin3f11_trail lin3e213_train lin3e216_room lin3f14_child lin3f10_stage lin3e709_walk lin3e714_reserve lin3e707_token
 lin3e707_cost lin3e227_relay lin3e223_place lin3e20_zone lin3h05_origin lin3h94_tail lin3h94_fold lin3h96_series lin3i39_walk lin3f16_price
 lin3e704_size lin3e703_open lin3e703_balance lin3e224_rear lin3e223_cycle lin3i03_meter lin3i03_walk lin3i03_fold lin3i03_lead lin3i44_pass
 lin3v21_tight lin3v21_walk lin3x75_room lin3e93_sweep lin3e478_ratio lin3e478_gen lin3e478_seed lin3e134_tok.
Local Opaque trailIndex lin3f01_trail.headFits lin3e699_pin.measured.
Local Transparent upperP.
Definition leanHeadO o n h t : Prop := let m:=S n in let k:=level n in let v:=turnsLeftO o m h-1 in
 t<firstCount k (tailOffsetO o m) (tailSeedO o m) v+2 /\ firstTag k (tailOffsetO o m) (tailSeedO o m) v<>None.
Theorem lean_headO o n Q :
 let ka:=level n in let m:=S n in let k:=pairsO o Q in
 let j:=nextEight (indexO o Q+8) in let d:=twoExtra (S (S (countO o Q))) in
 first_dateO o ka<=Q -> 2*pairsO o (S Q)<=cntA m o -> (2^pK ka<=5*Yq ka j (2+d))%Z ->
 (15*Yq ka j (2+d)<4*2^pK ka)%Z -> leanHeadO o n k d.
Proof.
 intros ka m k j d L Count Up Edge.
 assert (K:3<=ka) by (unfold ka,level;lia).
 assert (Og:origin o<=1) by (destruct o;cbn [origin];lia).
 destruct (next_date o Q) as (Nk & _ & _). rewrite Nk in Count. fold k in Count. unfold fourMore in Count.
 set (a:=trailIndexO ka o k). set (u:=turnsLeftO o m k). set (i:=i0K ka+(a-2)).
 assert (Facts:4<=a /\ firstIndex o k=i0K ka+a /\ i+2=j /\ 2*d<=firstIndex o k /\ indexO o Q+8+6=i /\ 3<=d).
 { apply correct_dateO in L.
   unfold i,a,trailIndexO,pairBase,firstIndex,k,pairsO,j,nextEight,indexO,i0K,d,twoExtra,countO.
   pose proof (Nat.Div0.mul_div_le ka 2). (clear - H K L Og ka; lia). }
 destruct Facts as (A4 & X & Ei & Td & Eb & D3).
 assert (Lg:largeExp ka j d).
 { apply correct_dateO in L. unfold largeExp,j,d,nextEight,twoExtra,indexO,countO. lia. }
 assert (Ex:expOK i (2+d)) by (unfold largeExp in Lg;unfold expOK;lia).
 assert (Y1:(Yq ka j (2+d)=256*Yq ka i (2+d))%Z).
 { rewrite <-Ei. apply (lin3e134_tok.Yq_i2 ka K). unfold lin3e134_tok.expZ,expOK in *. lia. }
 assert (Y2:(256*Yq ka i (2+d)=1021*Yq ka i (1+d))%Z).
 { apply (lin3e134_tok.Yq_j1 ka K i (1+d) ltac:(lia)). unfold lin3e134_tok.expZ,expOK in *. lia. }
 assert (N:2*k+4<=cntA m o) by lia.
 assert (M:m+3=ka) by (unfold m,ka,level;lia).
 destruct (turns_specO o m k N) as (U & Lc). fold u in U,Lc.
 assert (Z:cntA m o+origin o=i0K ka+a+2*u+leftCountO o m) by (unfold firstIndex in X;lia).
 pose proof (align_lastO o m i u ltac:(unfold i;lia)) as H. rewrite M in H.
 destruct (seed_casesO o m) as (B & D). rewrite M in D.
 unfold leanHeadO. cbv zeta. fold ka m u.
 destruct u as [|v];[(clear - U d ka m;lia)|]. replace (S v-1) with v by lia.
 pose proof (Z.pow_pos_nonneg 2 (pK ka) ltac:(clear;lia) ltac:(unfold pK;(clear - ka;lia))) as Xp.
 set (T:=(2^pK ka)%Z) in *.
 pose proof (lin3w26_lean.count_above ka i d _ _ v B D ltac:(clear - D3 d;lia) Ex H ltac:(fold T;(clear - A4 Edge T Xp Y1 Y2 a d i j ka;lia))) as Low.
 pose proof (count_tight ka i d _ _ v B D Ex H ltac:(fold T;lia)) as High.
 split;[exact Low|]. unfold firstTag.
 destruct (all_schedules ka (tailOffsetO o m) (tailSeedO o m) v B D) as (_ & (X0 & _) & _).
 apply lin3w26_lean.tag_lean;[|exact X0].
 replace (firstCount ka (tailOffsetO o m) (tailSeedO o m) v+1) with d by lia.
 destruct (lin3w26_lean.price_split ka i d (start_at ka (tailOffsetO o m)+8*Z.of_nat v)%Z Ex ltac:(clear - A4 H a i ka m;lia) X0) as (e & P & Q1 & Q2).
 fold T in Q1. apply (Z.mul_lt_mono_pos_r (2^e) _ _ P). lia.
Qed.
End lin3xu5_head.

Module lin3xu5_route.
(* CrossOne with a lean head for every route (one_route); oneW is the size of the register when it leaves. *)
Import lin3e221_loop lin3r_rules lin3b2_rle lin3d28_dd lin3e37_lean lin3e108_l1s lin3e137_cnt lin3e221_blocks lin3e308_test lin3e368_origin
 lin3e36_res lin3e36_resK lin3e92_inv lin3e83_law lin3e35_kap lin3e92_crossz lin3e224_class lin3f01_enter lin3e331_unit lin3f01_tight lin3e707_train
 lin3f10_guard lin3f11_walk lin3f11_trail lin3e213_train lin3e216_room lin3f14_child lin3f10_stage lin3e709_walk lin3e714_reserve lin3e707_token
 lin3e707_cost lin3e227_relay lin3e223_place lin3e20_zone lin3h05_origin lin3h94_tail lin3h94_fold lin3h96_series lin3i39_walk lin3f16_price
 lin3e704_size lin3e703_open lin3e703_balance lin3e224_rear lin3e223_cycle lin3i03_meter lin3i03_walk lin3i03_fold lin3i03_lead lin3i44_pass
 lin3v21_tight lin3v21_walk lin3x75_room lin3e93_sweep lin3e478_ratio lin3e478_gen lin3e478_seed lin3e134_tok lin3xt6_route lin3xt4_gap lin3xu5_head.
Local Opaque trailIndex lin3f01_trail.headFits lin3e699_pin.measured.
Local Transparent upperP.
Theorem one_route o n (RT:Route o n) Q Fb s0 m0 R :
 let ka:=level n in let m:=S n in let k:=pairsO o Q in
 let j:=nextEight (indexO o Q+8) in let d:=twoExtra (S (S (countO o Q))) in
 let a:=trailIndexO ka o k in let u:=turnsLeftO o m k in
 let g:=(bigToken s0 m0-2)%N in
 first_dateO o ka<=Q -> 2*pairsO o (S Q)<=cntA m o ->
 gates ka (indexO o Q+8) (S (S (countO o Q))) -> carryData ka (indexO o Q+8) (S (S (countO o Q))) s0 m0 ->
 ~enables ka j d -> leanHeadO o n k d -> 4<=u ->
 rt_land RT Fb k a d g R (gapP RT u d) R.
Proof.
 intros ka m k j d a u g L Count Gt Cd Bad (Lh1 & Lh2) U4.
 assert (K:3<=ka) by (unfold ka,level;lia).
 assert (Pay:(L6K ka<=g)%N).
 { exact (big_gap ka _ (proj1 (base_data _ _ _ _ _ K (ordinary_gates _ _ _ K Gt) Cd))). }
 destruct (carried_token ka _ _ s0 m0 K Gt Cd) as ((Tlo & Thi) & Tm).
 assert (Eg:Z.of_N g=(Z.of_N (bigToken s0 m0)-2)%Z).
 { unfold g. rewrite N2Z.inj_sub;[reflexivity|]. unfold bigToken. lia. }
 rewrite <-Eg in Tlo,Thi,Tm.
 assert (Rg:lin3e105_skel.rN g=3).
 { unfold lin3e105_skel.rN. apply Nat2Z.inj. rewrite N_nat_Z,N2Z.inj_mod. exact Tm. }
 pose proof (lin3e213_train.four_pos (upperP ka)) as Fp.
 destruct (lin3xt4_oser.series_one_lean o n Q g L Count Gt Bad Pay ltac:(fold ka;lia) Lh1 Lh2) as ((Ser & T14) & U1 & Sm & Ei).
 fold ka m k j d a u in Ser,T14,Sm,Ei.
 assert (Facts:4<=a /\ firstIndex o k=i0K ka+a /\ 2*k+4<=cntA m o /\ 1<=d).
 { destruct (next_date o Q) as (Nk & _ & _). rewrite Nk in Count. fold k in Count. unfold fourMore in Count.
   pose proof L as L'. apply correct_dateO in L'. assert (Og:origin o<=1) by (destruct o;cbn [origin];(clear;lia)).
   unfold a,trailIndexO,pairBase,firstIndex,k,pairsO,i0K,d,twoExtra in *.
   pose proof (Nat.Div0.mul_div_le ka 2). clear - Count H K L' Og Tm g ka m;lia. }
 destruct Facts as (A4 & X & N & D1).
 refine (gap_route o n RT Fb k a d g R A4 X N D1 Sm U4 Ser T14 ltac:(fold ka;lia) Rg _).
 fold ka.
 destruct (lin3x75_pass.price_one o n Q L Count Gt Bad) as (Ex & Price). fold ka k a d in Ex,Price.
 pose proof (refused_token ka _ d K D1 Ex Price) as Ct. rewrite cap_small in Ct.
 pose proof (Z.mul_div_le (tokJ ka (i0K ka+(a-2)+2) (d+2)-14) 3 ltac:(clear;lia)) as Dv.
 assert (D0':(0<=(tokJ ka (i0K ka+(a-2)+2) (d+2)-14)/3)%Z) by (apply Z.div_pos;(clear - T14 a d ka;lia)).
 pose proof (lin3e216_room.compare_p4 (PK ka+4) (upperP ka) ltac:(unfold upperP,Pnx;(clear - A4 a ka;lia))) as W.
 replace (PK ka+4) with (S (S (S (S (PK ka))))) in W by (clear - ka;lia). rewrite !lin3e213_train.fourS in W.
 pose proof (compare_p4 (P0K ka) (upperP ka) ltac:(unfold upperP,Pnx,PK;(clear - A4 a ka;lia))) as W0.
 pose proof (lin3e213_train.four_pos (PK ka)) as F0.
 unfold lin3v21_three.leanGap. rewrite Z2N.id by (clear - A4 Ct F0 Tlo Tm W a d g ka;lia). clear - A4 Ct F0 Tlo Tm W W0 a d g ka;lia.
Qed.
Definition oneW {o n} (RT:Route o n) u t := rt_w RT+u*(PK (level n)+3)+t-(tailSeedO o (S n)+1).
Lemma gapW_side o n (RT:Route o n) u t : rt_x RT=1 -> 1<=t -> gapW RT u t=oneW RT u t+(if lastSide (rt_f RT) u then 1 else 0).
Proof.
 intros X T. unfold gapW,oneW,endS. rewrite X. cbn [lin3xt6_core.offX].
 pose proof (rt_size RT) as Sz. pose proof (rt_tag RT) as Tg.
 destruct (lastSide (rt_f RT) u);(clear - Sz T Tg;lia).
Qed.
End lin3xu5_route.

Module lin3xu5_reg.
(* CrossOne with a lean head on the pinch and the fold: the reading of the rear (one_reading_reg) and the sizes on the two routes. *)
Import lin3e221_loop lin3r_rules lin3b2_rle lin3e223_token lin3e368_origin lin3e36_res lin3e91_chain lin3e699_guard lin3e20_zone lin3e223_place
 lin3e456_mar lin3e705_end lin3f01_site lin3e787_stop lin3e700_space lin3e712_rest lin3i05_law lin3i08_pass lin3i03_meter lin3e731_render
 lin3e136_foldv lin3f01_enter lin3f15_child lin3e220_choice lin3v04_pass lin3xt6_core lin3xt6_route lin3xt6_three lin3e137_cnt lin3e35_kap
 lin3e93_sweep lin3xt6_reg lin3xt4_gap lin3xu5_head lin3xu5_route.
Local Opaque trailIndex lin3f01_trail.headFits lin3e699_pin.measured previousGaps.
Local Transparent upperP.
Lemma one_facts n rear h a t g R : let k:=level n in let q:=lastTurn k in
 6<=k -> lin3e787_stop.chooseStop k q=lin3e787_stop.CrossOne -> (15*lin3e699_pin.measured k q<4*2^lin3e83_law.pK k)%Z ->
 tailData n q rear lin3e787_stop.CrossOne h a t g R ->
 h=18+4*q /\ a=trailIndex k h /\ t=3+2*(q+2) /\ R=trailRuns (previousGaps k q) rear /\
 (4<=turnsLeft (S n) (18+4*q) -> forall (RT:Route false n) Fb,rt_land RT Fb h a t g R (gapP RT (turnsLeft (S n) (18+4*q)) t) R).
Proof.
 intros k q K7 Stop Edge (Ea & s & mm & CD & TDm). cbv zeta in TDm. destruct TDm as (Hh & Ht & Hg & HR). fold k in Ea,CD.
 split;[exact Hh|]. split;[exact Ea|]. split;[exact Ht|]. split;[exact HR|]. intros U4 RT Fb.
 pose proof (lin3e700_space.room_to_cross n K7) as Room. fold k q in Room.
 pose proof (lin3f16_gates.previous_gates k q K7 eq_refl (proj1 Room)) as Gt.
 pose proof (lin3e787_stop.stop_exact k q K7 eq_refl) as Bad. rewrite Stop in Bad.
 cbv beta iota zeta delta [lin3e787_stop.stopSpec] in Bad.
 assert (Ej:lin3e227_relay.nextEight (20+8*q+8)=20+8*(q+2)) by (unfold lin3e227_relay.nextEight;lia).
 assert (Ed:lin3e227_relay.twoExtra (S (S (3+2*q)))=3+2*(q+2)) by (unfold lin3e227_relay.twoExtra;lia).
 pose proof (lin3xt4_ohead.lean_head_one n K7 Stop Edge) as Lh.
 pose proof (one_route false n RT q Fb s mm R (proj1 Room)) as T. cbv zeta in T.
 change (lin3h05_origin.indexO false q) with (20+8*q) in T. change (lin3h05_origin.countO false q) with (3+2*q) in T. rewrite Ej,Ed in T.
 change (lin3h05_origin.pairsO false q) with (18+4*q) in T.
 specialize (T ltac:(pose proof (lin3f01_site.last_room n K7) as Lr;fold k q in Lr;unfold lin3h05_origin.pairsO;cbn [lin3e368_origin.origin];lia) Gt CD Bad Lh U4).
 rewrite Ea,Hh,Ht,Hg. exact T.
Qed.
Theorem one_reading_reg n RT M rear (src:Q*tape) : RegRoute n RT M ->
 let m:=S n in let k:=level n in let q:=lastTurn k in let gs:=previousGaps k q in let w:=oneW RT (lin3v16_modes.uOne n) (3+2*(q+2)) in
 6<=k -> lin3e787_stop.chooseStop k q=lin3e787_stop.CrossOne -> (15*lin3e699_pin.measured k q<4*2^lin3e83_law.pK k)%Z ->
 4<=lin3v16_modes.uOne n -> gs<>[] -> w+length gs<=lin3e714_train.limit (upperP k) ->
 tailSite n q rear lin3e787_stop.CrossOne src ->
 exists dst,src -[tm]->+ dst /\ metAt (M (Fb1R m)) m (lin3h97_link.frontS 9 (upperP k) lin3f27_link.FE (w+length gs)) (den rear) dst.
Proof.
 cbv zeta. intros [Er Ex Ld] K7 Stop Edge U4 Ne Lim (h & a & t & g & R & TD & Pay & At).
 destruct (one_facts n rear h a t g R K7 Stop Edge TD) as (_ & _ & Ht & HR & L).
 specialize (L U4 RT (Fb1R (S n))). apply Ld in L. destruct (L src At) as (mid & Run & Met).
 fold (lin3v16_modes.uOne n) in Met. subst t R.
 pose proof (proj1 (lin3e707_token.large_scale (level n) ltac:(lia))) as Big.
 pose proof (gapW_side false n RT (lin3v16_modes.uOne n) (3+2*(lastTurn (level n)+2)) Ex ltac:(lia)) as Gw.
 pose proof (rt_size RT) as Sz. pose proof (rt_tag RT) as Tg0.
 destruct (lin3e715_saved.saved_gaps (level n) (lastTurn (level n)) K7) as (_ & Tg).
 assert (P0:128<=upperP (S (S n)+2)).
 { change (S (S n)+2) with (level n). unfold upperP,Pnx,PK. lia. }
 change (upperP (level n)) with (upperP (S (S n)+2)) in Tg,Lim.
 set (w:=oneW RT (lin3v16_modes.uOne n) (3+2*(lastTurn (level n)+2))) in *.
 assert (PKb:422<=PK (level n)) by (unfold PK;lia).
 assert (Mu:4*(PK (level n)+3)<=lin3v16_modes.uOne n*(PK (level n)+3)) by (apply Nat.mul_le_mono_r;exact U4).
 assert (Q64:64<=w) by (unfold w,oneW;lia).
 unfold gapP in Met. rewrite Er,Ex,Gw in Met.
 destruct (lin3e709_walk.lastSide (rt_f RT) (lin3v16_modes.uOne n)).
 - destruct (previousGaps (level n) (lastTurn (level n))) as [|g0 gs'];[exfalso;exact (Ne eq_refl)|].
   inversion Tg as [|x xs Tg1 Tg2]. subst x xs. cbn [length] in *.
   destruct (lin3i08_root.met_turn (M (Fb1R (S n))) (S n) (w+1) g0 gs' rear mid P0 Tg1 ltac:(lia) ltac:(lia) Met) as (d1 & R1 & Pa1).
   destruct (lin3i08_root.met_gaps (M (Fb1R (S n))) (S n) (w+1) gs' rear d1 P0 Tg2 ltac:(lia) ltac:(lia) Pa1) as (d2 & R2 & Pa2).
   exists d2. split;[exact (progress_evstep_trans _ _ _ _ Run (evstep_trans _ _ _ _ R1 R2))|].
   replace (w+S (length gs')) with (w+1+length gs') by lia. exact Pa2.
 - rewrite Nat.add_0_r in Met.
   destruct (lin3i47_metfront.met_entered_any (M (Fb1R (S n))) (S n) false w 3 _ _ mid P0 Tg Q64 Lim (or_introl eq_refl) Met) as (dst & R1 & At1).
   exists dst. split;[exact (progress_evstep_trans _ _ _ _ Run R1)|exact At1].
Qed.
Lemma oneW_pinch n Ev Two : oneW (route_odd n Ev Two) (lin3v16_modes.uOne n) (3+2*(lastTurn (level n)+2))=lin3v16_modes.qeOneP n.
Proof.
 unfold oneW,route_odd,lin3v16_modes.qeOneP. cbn [rt_w].
 change (lin3h94_tail.tailSeedO false (S n)) with (lin3e705_end.tailSeed (S n)). unfold lin3e705_end.tailSeed. rewrite Ev,Two. lia.
Qed.
Lemma oneW_fold n Ev One : oneW (route_even false n Ev One) (lin3v16_modes.uOne n) (3+2*(lastTurn (level n)+2))=lin3v16_modes.qeOneF n.
Proof.
 unfold oneW,route_even,lin3v16_modes.qeOneF. cbn [rt_w]. unfold lin3h94_tail.tailSeedO. rewrite Ev,One. lia.
Qed.
End lin3xu5_reg.

Module lin3xu5_line.
(* CrossOne with a lean head on the line: the pass of the last turn (pass_one_lean). The front afterwards depends on the parity of the turns (frontLean). *)
Import lin3e83_law Znumtheory Zpow_facts lin3e92_inv lin3e36_res lin3e221_loop lin3e227_relay lin3h05_origin lin3e137_cnt.
Local Open Scope nat_scope.
Local Notation lastTurnL := lin3h92_meter.lastTurnL.
Local Opaque balanceAt.
Local Notation wid n := (fun FbN=>lin3e395_band.initial_width (S n) FbN).
Section One.
Variables (n:nat).
Local Notation ka := (level n).
Local Notation QL := (lastTurnL ka).
Local Notation kk := (lin3h05_origin.pairsO true QL).
Local Notation jj := (lin3e227_relay.nextEight (lin3h05_origin.indexO true QL+8)).
Local Notation dd := (lin3e227_relay.twoExtra (S (S (lin3h05_origin.countO true QL)))).
Local Notation uu := (lin3h94_tail.turnsLeftO true (S n) kk).
Definition frontLean : lin3f27_link.front := if Nat.even uu then lin3f27_link.FV else lin3f27_link.FE.
Theorem pass_one_lean : ka mod 4=1 -> 9<=ka -> lin3h05_origin.first_dateO true ka<=QL ->
 ~lin3e221_blocks.enables ka jj dd -> lin3xu5_head.leanHeadO true n kk dd ->
 lin3x07_site.passF n (wid n) frontLean (lin3x32_one.qeOne n).
Proof.
 intros Irr K FD Bad Lh FbN Rr c Bs.
 destruct (lin3v20_room.stop_room n Irr K) as (Ev & Lc & Count & _ & Fit & _ & U4 & _).
 destruct (lin3x75_tail.tail_oneO_any true n FbN QL Rr c FD Count Fit Bad Bs) as (s & x & mid & Run1 & Gt & Cd & Tl).
 pose proof (lin3xu5_route.one_route true n (lin3xt6_route.route_even true n Ev Lc) QL FbN s x Rr FD Count Gt Cd Bad Lh U4 mid Tl) as (dst & Run2 & Md).
 exists dst,3. split;[exact (evstep_progress_trans _ _ _ _ Run1 Run2)|]. split;[left;reflexivity|].
 unfold lin3xt4_gap.gapP in Md.
 rewrite (lin3xu5_route.gapW_side true n (lin3xt6_route.route_even true n Ev Lc) uu dd eq_refl ltac:(unfold lin3e227_relay.twoExtra;clear;lia)) in Md.
 assert (W:lin3xu5_route.oneW (lin3xt6_route.route_even true n Ev Lc) uu dd=lin3x32_one.qeOne n).
 { unfold lin3xu5_route.oneW,lin3xt6_route.route_even,lin3x32_one.qeOne. cbn [lin3xt6_route.rt_w]. unfold lin3h94_tail.tailSeedO. rewrite Ev,Lc. clear. lia. }
 rewrite W in Md. unfold frontLean.
 change (lin3e709_walk.lastSide (lin3xt6_route.rt_f (lin3xt6_route.route_even true n Ev Lc)) uu) with (xorb false (Nat.even uu)) in Md.
 destruct (Nat.even uu);exact Md.
Qed.
End One.
End lin3xu5_line.
