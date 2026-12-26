From BusyCoq Require BB62 Helper Individual62 TM.
From L3 Require lin3e478_ratio lin3e478_gen lin3e478_seed lin3v21_three lin3w26_lean lin3e134_tok lin3e308_gate lin3b2_rle lin3d28_dd lin3e105_skel lin3e108_l1s lin3e137_cnt lin3e20_zone lin3e213_train lin3e216_room lin3e221_blocks lin3e221_loop lin3e223_cycle lin3e223_place lin3e224_class lin3e224_rear lin3e227_relay lin3e308_test lin3e331_unit lin3e35_kap lin3e368_origin lin3e36_res lin3e36_resK lin3e37_lean lin3e395_band lin3e51_sweepv lin3e703_balance lin3e703_open lin3e704_size lin3e707_cost lin3e707_token lin3e707_train lin3e709_walk lin3e714_reserve lin3e83_law lin3e92_crossz lin3e92_inv lin3e93_sweep lin3f01_enter lin3f01_tight lin3f10_guard lin3f10_stage lin3f11_trail lin3f11_walk lin3f14_child lin3f16_price lin3h05_origin lin3h94_fold lin3h94_tail lin3h96_series lin3i03_fold lin3i03_lead lin3i03_meter lin3i03_walk lin3i39_tail lin3i39_walk lin3i44_pass lin3r_rules lin3v21_tight lin3v21_walk lin3x75_room lin3x75_tail lin3x75_pass.
From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require Import lin3e221_loop.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle lin3d28_dd lin3e20_zone.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e227_relay lin3e37_lean lin3e108_l1s lin3e137_cnt lin3e223_cycle lin3e223_place lin3e224_rear lin3e221_blocks lin3e308_test lin3e368_origin lin3e36_res lin3e36_resK lin3e92_inv lin3e83_law lin3e35_kap lin3e703_open lin3e703_balance lin3e704_size lin3e92_crossz lin3e224_class lin3f01_tight lin3f01_enter lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque trailIndex lin3f01_trail.headFits lin3e699_pin.measured.
From L3 Require Import lin3e331_unit lin3f01_tight lin3e707_train lin3f10_guard lin3f11_walk lin3f11_trail lin3e213_train lin3e216_room lin3f14_child lin3f10_stage lin3e709_walk lin3e714_reserve lin3e707_token lin3e707_cost lin3e227_relay lin3e223_place lin3e20_zone lin3h05_origin lin3h94_tail lin3h94_fold lin3h96_series lin3i39_walk lin3f16_price lin3e704_size lin3e703_open lin3e703_balance lin3e224_rear lin3e223_cycle lin3i03_meter lin3i03_walk lin3i03_fold lin3i03_lead lin3i44_pass lin3v21_tight lin3v21_walk lin3x75_room lin3e93_sweep.
Local Open Scope nat_scope.
Local Transparent upperP.
From L3 Require Import lin3e478_ratio lin3e478_gen lin3e478_seed lin3e134_tok.
Local Open Scope nat_scope.
(* lin3xu5_head: the trail head of a CrossOne stop is LEAN when 15*Yq ka j (2+d) < 4 X at the refused crossing (j,d), for either origin o of the pairs (false: pinch, fold, child; true: line).  Arithmetic of the token schedule only: no register, no margin, no reserve cap.
   Yq ka j (2+d) is measured on pinch, fold, child and measuredL on the line, so the premise is R > 15/4 (R = X/y); X <= 5*Yq is the refused crossing itself.  Level a variable.
   leanHeadO is lin3v21_three.leanHead for either origin (equal by conversion at o = false).  Proof text lin3w26_lean.lean_head / lin3xt4_ohead.lean_head_one. *)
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
   pose proof (Nat.Div0.mul_div_le ka 2). lia. }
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
 destruct u as [|v];[lia|]. replace (S v-1) with v by lia.
 pose proof (Z.pow_pos_nonneg 2 (pK ka) ltac:(lia) ltac:(unfold pK;lia)) as Xp.
 set (T:=(2^pK ka)%Z) in *.
 pose proof (lin3w26_lean.count_above ka i d _ _ v B D ltac:(lia) Ex H ltac:(fold T;lia)) as Low.
 pose proof (count_tight ka i d _ _ v B D Ex H ltac:(fold T;lia)) as High.
 split;[exact Low|]. unfold firstTag.
 destruct (all_schedules ka (tailOffsetO o m) (tailSeedO o m) v B D) as (_ & (X0 & _) & _).
 apply lin3w26_lean.tag_lean;[|exact X0].
 replace (firstCount ka (tailOffsetO o m) (tailSeedO o m) v+1) with d by lia.
 destruct (lin3w26_lean.price_split ka i d (start_at ka (tailOffsetO o m)+8*Z.of_nat v)%Z Ex ltac:(lia) X0) as (e & P & Q1 & Q2).
 fold T in Q1. apply (Z.mul_lt_mono_pos_r (2^e) _ _ P). lia.
Qed.
