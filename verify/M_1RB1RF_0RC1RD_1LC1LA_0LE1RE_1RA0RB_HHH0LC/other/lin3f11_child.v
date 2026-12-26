From L3 Require lin3e108_l1s lin3e134_tok lin3e137_cnt lin3e221_loop lin3e224_class lin3e35_kap lin3e368_origin lin3e36_res lin3e37_lean lin3e477_index lin3e478_seed lin3e699_guard lin3e699_pin lin3e700_space lin3e705_end lin3e706_single lin3e787_stop lin3e83_law lin3e92_crossz lin3e92_inv lin3f01_guard lin3f01_site lin3f01_tight lin3f11_trail lin3f11_walk.
From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require Import lin3e221_loop.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e37_lean lin3e108_l1s lin3e134_tok lin3e137_cnt lin3e368_origin lin3e36_res lin3e92_inv lin3e83_law lin3e35_kap lin3e700_space lin3e705_end lin3e92_crossz lin3e224_class lin3e787_stop lin3f01_tight lin3e699_guard lin3e699_pin lin3f01_site lin3f01_guard.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3f01_enter.trailIndex lin3f01_trail.headFits measured.
From L3 Require Import lin3e478_seed lin3e705_end lin3e706_single lin3f01_tight lin3f01_site lin3f01_guard lin3e477_index lin3f11_walk lin3f11_trail.
Local Open Scope nat_scope.
Theorem four_series n q rear h a t g R :
 let ka:=level n in let m:=S n in let u:=turnsLeft m h in
 partialSpace n q -> 2*(18+4*q)+12<=cntA m false ->
 chooseStop ka q=CrossFour -> tailArith ka q CrossFour ->
 tailData n q rear CrossFour h a t g R -> (L6K ka<=g)%N ->
 seriesW ka g t (tailSeed m+1) u (trlO ka (i0K ka+(a-2)) t g [] (finalPlan n h)) /\
 1<=t /\ 2*t+2*u<=cntA m false.
Proof.
 intros ka m u Room Room2 Stop Ar TD Pay.
 destruct (turn_facts n q Room) as (K & J & E & I0 & F & Count).
 fold ka in K,I0,E,J.
 set (k:=18+4*q) in *. set (d:=3+2*(q+2)) in *. set (j:=firstIndex false k) in *.
 destruct TD as (Ea & s & mm & CD & TDm). cbv zeta in TDm. fold ka in Ea,TDm.
 destruct TDm as (Hh & Ht & Hg & HR). fold k in Hh. fold d in Ht.
 destruct (index_facts ka k 3 I0) as (_ & A4 & Xa & Ei & _). fold j in Ei.
 replace (k+3) with h in A4,Xa,Ei by lia. rewrite <-Ea in A4,Xa,Ei.
 set (i:=i0K ka+(a-2)) in *.
 assert (Ii:i=j+4) by lia.
 assert (U:Yq ka j (2+d)=lin3e699_pin.measured ka q).
 { rewrite J. exact (meter_formula ka (q+2)). }
 unfold largeExp in E.
 assert (I2:forall i c,(0<=lin3e134_tok.expZ i c)%Z -> Yq ka (i+2) c=(256*Yq ka i c)%Z)
   by (intros i' c;apply (lin3e134_tok.Yq_i2 ka K)).
 assert (J1:forall i c,2<=c -> (0<=lin3e134_tok.expZ i (S c))%Z ->
   (256*Yq ka i (S c)=1021*Yq ka i c)%Z) by (intros i' c;apply (lin3e134_tok.Yq_j1 ka K)).
 assert (Pos:(0<2^pK ka)%Z) by (apply Z.pow_pos_nonneg;unfold pK;lia).
 pose proof (J1 j (2+d) ltac:(lia) ltac:(unfold lin3e134_tok.expZ;lia)) as B0.
 change (S (2+d)) with (2+S d) in B0.
 pose proof (I2 j (2+S d) ltac:(unfold lin3e134_tok.expZ;lia)) as A0.
 pose proof (I2 (j+2) (2+S d) ltac:(unfold lin3e134_tok.expZ;lia)) as A1.
 replace (j+2+2) with (j+4) in A1 by lia.
 pose proof (J1 (j+4) (2+S d) ltac:(lia) ltac:(unfold lin3e134_tok.expZ;lia)) as B1.
 change (S (2+S d)) with (2+S (S d)) in B1.
 rewrite <-Ii in A1,B1. rewrite <-Ht in B1.
 assert (Ex:expOK i (2+t)) by (unfold expOK;lia).
 assert (Low:(5*256*1021*lin3e699_pin.measured ka q<2^pK ka)%Z).
 { unfold chooseStop in Stop. cbv zeta in Stop.
   repeat (match type of Stop with context[Z.leb ?x ?y]=>destruct (Z.leb_spec x y) end;
     try discriminate). lia. }
 cbv beta iota zeta delta [tailArith] in Ar.
 assert (M:m+3=ka) by (unfold m,ka,level;lia).
 assert (N:2*h+4<=cntA m false) by lia.
 destruct (turns_spec m h N) as (Up & L). fold u in Up,L.
 assert (Z:cntA m false=i0K ka+a+2*u+leftCount m)
   by (unfold firstIndex,origin in Xa;lia).
 pose proof (align_last m i u ltac:(unfold i;lia)) as H. rewrite M in H.
 destruct (seed_cases m) as (B & D). rewrite M in D.
 assert (T1:1<=t) by lia.
 split;[|split;[exact T1|unfold firstIndex,origin in Xa;lia]].
 unfold finalPlan. fold m ka u.
 destruct u as [|v] eqn:Eu;[lia|]. replace (S v-1) with v by lia.
 assert (Tight:(2^pK ka<=1280*Yq ka i (2+t))%Z) by (destruct Ar;lia).
 pose proof (count_tight ka i t _ _ v B D Ex H Tight) as Ct.
 assert (Sl:firstCount ka (tailOffset m) (tailSeed m) v+2<=t \/
            firstTag ka (tailOffset m) (tailSeed m) v=None).
 { destruct (le_lt_dec (firstCount ka (tailOffset m) (tailSeed m) v+2) t) as [Le|Lt];[left;exact Le|].
   destruct Ar as [Ar|Ar].
   - assert (E1:expOK i (2+(t-1))) by (unfold expOK in *;lia).
     assert (Y1:(2^pK ka<=1280*Yq ka i (2+(t-1)))%Z).
     { replace (2+(t-1)) with (2+S d) by lia. lia. }
     pose proof (count_tight ka i (t-1) _ _ v B D E1 H Y1). lia.
   - right. destruct (all_schedules ka (tailOffset m) (tailSeed m) v B D) as (_ & (Hx & _) & _).
     unfold firstTag. apply tag_full;[exact Hx|].
     replace (firstCount ka (tailOffset m) (tailSeed m) v+1) with t by lia.
     exact (price_full ka i t (start_at ka (tailOffset m)+8*Z.of_nat v) Ex ltac:(lia) Hx ltac:(lia)). }
 assert (Exp:expOK i (t+1)) by (unfold expOK in *;lia).
 assert (C:(capK ka<=tokJ ka i (t+1))%Z).
 { apply (proj2 (lin3e134_tok.cross_Y ka ltac:(lia) i (t+1) ltac:(lia)
     ltac:(unfold lin3e134_tok.expZ,expOK in *;lia))).
   replace (t+1) with (2+S d) by lia. lia. }
 exact (plan_seriesW ka _ _ v i t g K B D Ct Sl H Exp Pay C).
Qed.
Local Transparent pK P0K cntA.
Lemma count_small n : cntA (S n) false<=P0K (level n).
Proof.
 set (k:=level n).
 pose proof (last_margin (S n) false) as J. cbv zeta in J.
 replace (S n+3) with k in J by (unfold k,level;lia).
 unfold pK,lin3e134_tok.expZ,last_index in J. cbn [Nat.add] in J.
 destruct (Nat.even (S n));lia.
Qed.
Local Opaque pK P0K cntA.
