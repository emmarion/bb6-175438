(* 5 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require Import b2_to_e25_far2 e101_to_e121_lev e105_to_e107_skel e105_to_e707_train e111_to_e612_bound e115_to_e362_gate e123_to_e707_start
 e184_to_e227_upper e200_to_i39_walk e202_to_i05_turn e20_to_ex5_tie e227_to_e335_child e22_to_e55_even e259_to_i38_budget e308_factor_to_test
 e331_pack_to_pack e33_to_e115_p10 e450_to_xi2_site e451_to_e451_guard e477_to_f03_head e491_to_e706_join e499_to_e512_hit e708_to_e709_stage
 e708_to_x04_series e74_to_e196_spill e82_to_e456_cap e83_to_e89_tokj e84_to_e714_step e89_to_e701_range e92_to_e509_factor h94_to_x28_fser.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3f12_gap.
Import Individual62 lin3e105_skel lin3e35_kap lin3e37_lean lin3e707_cost lin3e707_token lin3e707_train lin3f10_guard lin3f10_train lin3k_phi
 lin3e0_fastphi lin3e55_even lin3f11_walk lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition resM (b:bool) (xs:list N) (g:N) :=
 if b then match xs with []=>4+rN g mod 2 | _=>rN g end else rN g.
Definition afterM r k (b:bool) q c :=
 if b then snugR r k K1 1 q c else snugR r k KE 0 q c.
Theorem gap_trainM r k b w xs g s :
 rOK r -> 3<=k -> 65<=w -> w+length xs+1<=ceiling k ->
 Forall (broad k) xs -> broad k g -> leavingM r k b w s ->
 exists d,vtrain s (xs++[g])=Some d /\
 afterM r k b (w+length xs+1-(if b then 2 else 0)) (resM b xs g) d.
Proof.
 intros R0 K Q C B D L.
 destruct b;cbn [afterM leavingM resM] in *.
 - destruct (large_scale k K) as (A & P & H).
   pose proof (small_cost (P0K k) w ltac:(lia) ltac:(unfold ceiling in C;lia)).
   destruct xs as [|x xs].
   + destruct D as (U & V).
     destruct (unwrap_r r (p4 (PK k)) 0 w s g R0 ltac:(lia) ltac:(lia) L ltac:(lia) V) as (a & E & F).
     change (snugR r k K1 1 (w-1) (4+rN g mod 2) a) in F.
     exists a. cbn [app vtrain length]. rewrite E. split;[reflexivity|].
     replace (w+0+1-2) with (w-1) by lia. exact F.
   + inversion B as [|? ? (U & V) T];subst.
     destruct (unwrap_r r (p4 (PK k)) 0 w s x R0 ltac:(lia) ltac:(lia) L ltac:(lia) V) as (a & E & F).
     change (snugR r k K1 1 (w-1) (4+rN x mod 2) a) in F.
     cbn [app vtrain length] in C |- *. rewrite E.
     destruct (broad_train_r r k K1 1 _ _ R0 K ltac:(discriminate) T D (w-1) _ _ ltac:(lia) ltac:(lia) F) as (d & Y & Z).
     replace (w+S (length xs)+1-2) with (w-1+length xs+1) by lia.
     exists d;auto.
 - destruct (broad_train_r r k KE 0 _ _ R0 K ltac:(discriminate) B D w _ _ ltac:(lia) C L) as (d & Y & Z).
   rewrite Nat.sub_0_r. exists d;auto.
Qed.
Lemma six_gap k : N.of_nat (6*Lp (PK k))=L6K k.
Proof. rewrite <-LpN_nat6,N2Nat.id,LpF_eq. reflexivity. Qed.
Theorem gap_six r k b w xs s :
 rOK r -> 3<=k -> 65<=w -> w+length xs+1<=ceiling k ->
 Forall (broad k) xs -> leavingM r k b w s ->
 exists d,vtrain s (xs++[N.of_nat (6*Lp (PK k))])=Some d /\
 afterM r k b (w+length xs+1-(if b then 2 else 0)) (resM b xs (L6K k)) d.
Proof.
 intros R0 K Q C B L. rewrite six_gap.
 exact (gap_trainM r k b w xs _ s R0 K Q C B (proj1 (last_gap k K)) L).
Qed.
End lin3f12_gap.

Module lin3f11_child.
Import lin3e221_loop lin3e37_lean lin3e108_l1s lin3e134_tok lin3e137_cnt lin3e368_origin lin3e36_res lin3e92_inv lin3e83_law lin3e35_kap
 lin3e700_space lin3e92_crossz lin3e224_class lin3e787_stop lin3e699_guard lin3e699_pin lin3e478_seed lin3e705_end lin3e706_single lin3f01_tight
 lin3f01_site lin3f01_guard lin3e477_index lin3f11_walk lin3f11_trail.
Local Opaque lin3f01_enter.trailIndex lin3f01_trail.headFits measured.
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
 assert (Pos:(0<2^pK ka)%Z) by (apply Z.pow_pos_nonneg;unfold pK;(clear - ka;lia)).
 pose proof (J1 j (2+d) ltac:(clear - d;lia) ltac:(unfold lin3e134_tok.expZ;(clear - A4 J d j;lia))) as B0.
 change (S (2+d)) with (2+S d) in B0.
 pose proof (I2 j (2+S d) ltac:(unfold lin3e134_tok.expZ;lia)) as A0.
 pose proof (I2 (j+2) (2+S d) ltac:(unfold lin3e134_tok.expZ;(clear - A4 J d j;lia))) as A1.
 replace (j+2+2) with (j+4) in A1 by lia.
 pose proof (J1 (j+4) (2+S d) ltac:(lia) ltac:(unfold lin3e134_tok.expZ;lia)) as B1.
 change (S (2+S d)) with (2+S (S d)) in B1.
 rewrite <-Ii in A1,B1. rewrite <-Ht in B1.
 assert (Ex:expOK i (2+t)) by (unfold expOK;(clear - A4 Ei Ht J d i j;lia)).
 assert (Low:(5*256*1021*lin3e699_pin.measured ka q<2^pK ka)%Z).
 { unfold chooseStop in Stop. cbv zeta in Stop.
   repeat (match type of Stop with context[Z.leb ?x ?y]=>destruct (Z.leb_spec x y) end;
     try discriminate). lia. }
 cbv beta iota zeta delta [tailArith] in Ar.
 assert (M:m+3=ka) by (unfold m,ka,level;lia).
 assert (N:2*h+4<=cntA m false) by (clear - A4 Hh Room2 k m;lia).
 destruct (turns_spec m h N) as (Up & L). fold u in Up,L.
 assert (Z:cntA m false=i0K ka+a+2*u+leftCount m)
   by (unfold firstIndex,origin in Xa;(clear - A4 Ei Hh J L i j k ka m u;lia)).
 pose proof (align_last m i u ltac:(unfold i;(clear - A4 Ei Hh J L i j k ka m u;lia))) as H. rewrite M in H.
 destruct (seed_cases m) as (B & D). rewrite M in D.
 assert (T1:1<=t) by lia.
 split;[|split;[exact T1|unfold firstIndex,origin in Xa;lia]].
 unfold finalPlan. fold m ka u.
 destruct u as [|v] eqn:Eu;[(clear - Up i ka m;lia)|]. replace (S v-1) with v by (clear - A4;lia).
 assert (Tight:(2^pK ka<=1280*Yq ka i (2+t))%Z) by (destruct Ar;(clear - A0 A1 A4 B0 B1 H0 Low U d i j ka;lia)).
 pose proof (count_tight ka i t _ _ v B D Ex H Tight) as Ct.
 assert (Sl:firstCount ka (tailOffset m) (tailSeed m) v+2<=t \/
            firstTag ka (tailOffset m) (tailSeed m) v=None).
 { destruct (le_lt_dec (firstCount ka (tailOffset m) (tailSeed m) v+2) t) as [Le|Lt];[left;exact Le|].
   destruct Ar as [Ar|Ar].
   - assert (E1:expOK i (2+(t-1))) by (unfold expOK in *;(clear - A4 Ei Ht J T1 d i j;lia)).
     assert (Y1:(2^pK ka<=1280*Yq ka i (2+(t-1)))%Z).
     { replace (2+(t-1)) with (2+S d) by (clear - A4 Ht d;lia). lia. }
     pose proof (count_tight ka i (t-1) _ _ v B D E1 H Y1). clear - A4 H0 Ht Lt d ka m;lia.
   - right. destruct (all_schedules ka (tailOffset m) (tailSeed m) v B D) as (_ & (Hx & _) & _).
     unfold firstTag. apply tag_full;[exact Hx|].
     replace (firstCount ka (tailOffset m) (tailSeed m) v+1) with t by lia.
     exact (price_full ka i t (start_at ka (tailOffset m)+8*Z.of_nat v) Ex ltac:(clear - A4 H i ka m;lia) Hx ltac:(clear - A0 A1 A4 Ar B0 B1 E Ei H Hx J M U d i j ka m;lia)). }
 assert (Exp:expOK i (t+1)) by (unfold expOK in *;(clear - A4 Ei Ht J T1 d i j;lia)).
 assert (C:(capK ka<=tokJ ka i (t+1))%Z).
 { apply (proj2 (lin3e134_tok.cross_Y ka ltac:(clear - K ka;lia) i (t+1) ltac:(clear - T1;lia)
     ltac:(unfold lin3e134_tok.expZ,expOK in *;(clear - Exp i;lia)))).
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
End lin3f11_child.

Module lin3h96_series.
Import lin3e221_loop lin3e37_lean lin3e108_l1s lin3e137_cnt lin3e223_cycle lin3e221_blocks lin3e308_test lin3e368_origin lin3e36_res lin3e92_inv
 lin3e83_law lin3e35_kap lin3e92_crossz lin3f01_enter lin3e478_seed lin3f01_tight lin3f11_walk lin3f11_trail lin3f11_child lin3h94_tail lin3h94_fold
 lin3h05_origin lin3e224_class lin3e227_relay.
Local Opaque trailIndex lin3f01_trail.headFits lin3e699_pin.measured.
Lemma count_smallO o n : cntA (S n) o<=P0K (level n).
Proof.
 pose proof (count_small n) as H. revert H. unfold cntA.
 destruct o,(Nat.even (S n));lia.
Qed.
Theorem series_gen o n Q g :
 let ka:=level n in let m:=S n in let k:=pairsO o Q in
 let j:=nextEight (indexO o Q+8) in let d:=twoExtra (S (S (countO o Q))) in
 let h:=S k in let a:=trailIndexO ka o h in let u:=turnsLeftO o m h in
 first_dateO o ka<=Q -> 2*pairsO o (S Q)<=cntA m o ->
 enables ka j d -> ~enables ka (j+2) (S d) -> (4*2^pK ka<=3840*Yq ka j (2+S d))%Z ->
 (L6K ka<=g)%N ->
 seriesW ka g (S d) (tailSeedO o m+1) u (trlO ka (i0K ka+(a-2)) (S d) g [] (finalPlanO o n h)) /\
 1<=u /\ 2*S d+2*u<=cntA m o+2.
Proof.
 intros ka m k j d h a u L Count En Bad Full Pay.
 assert (K:3<=ka) by (unfold ka,level;lia).
 assert (Og:origin o<=1) by (destruct o;cbn [origin];lia).
 destruct (next_date o Q) as (Nk & _ & _). rewrite Nk in Count. fold k in Count. unfold fourMore in Count.
 assert (Facts:4<=a /\ firstIndex o h=i0K ka+a /\ i0K ka+(a-2)=j /\ 2*S d<=firstIndex o h).
 { apply correct_dateO in L.
   unfold a,trailIndexO,pairBase,h,firstIndex,k,pairsO,j,nextEight,indexO,i0K,d,twoExtra,countO.
   pose proof (Nat.Div0.mul_div_le ka 2). clear - H K L Og ka;lia. }
 destruct Facts as (A4 & X & Ei & Td).
 assert (Lg:largeExp ka j d).
 { apply correct_dateO in L. unfold largeExp,j,d,nextEight,twoExtra,indexO,countO. lia. }
 pose proof (four_valid _ _ _ Lg) as V.
 rewrite <-Ei in Bad,Full,Lg,V,En.
 set (i:=i0K ka+(a-2)) in *.
 assert (Ex:expOK i (2+S d)) by (unfold largeExp in Lg;unfold expOK;(clear - A4 K Lg a d i ka;lia)).
 assert (Price:(2^pK ka<=1280*Yq ka i (2+S d))%Z).
 { apply (cross_fail ka i (S d) K);[apply V;lia|exact Ex|exact Bad]. }
 assert (N:2*h+4<=cntA m o) by (unfold h;lia).
 assert (M:m+3=ka) by (unfold m,ka,level;lia).
 destruct (turns_specO o m h N) as (U & Lc). fold u in U,Lc.
 assert (Z:cntA m o+origin o=i0K ka+a+2*u+leftCountO o m) by (unfold firstIndex in X;lia).
 pose proof (align_lastO o m i u ltac:(unfold i;(clear - A4 Z a ka m u;lia))) as H. rewrite M in H.
 destruct (seed_casesO o m) as (B & D). rewrite M in D.
 split;[|split;[exact U|unfold firstIndex in *;lia]].
 unfold finalPlanO. fold m ka u.
 destruct u as [|v] eqn:Eu;[lia|]. replace (S v-1) with v by lia.
 pose proof (count_tight ka i (S d) _ _ v B D Ex H Price) as Ct.
 assert (Sl:firstCount ka (tailOffsetO o m) (tailSeedO o m) v+2<=S d \/
            firstTag ka (tailOffsetO o m) (tailSeedO o m) v=None).
 { destruct (le_lt_dec (firstCount ka (tailOffsetO o m) (tailSeedO o m) v+2) (S d)) as [Le|Lt];[left;exact Le|].
   right. destruct (all_schedules ka (tailOffsetO o m) (tailSeedO o m) v B D) as (_ & (Hx & _) & _).
   unfold firstTag. apply tag_full;[exact Hx|].
   replace (firstCount ka (tailOffsetO o m) (tailSeedO o m) v+1) with (S d) by (clear - Ct Lt d ka m;lia).
   exact (price_full ka i (S d) (start_at ka (tailOffsetO o m)+8*Z.of_nat v) Ex ltac:(lia) Hx Full). }
 assert (Exp:expOK i (S d+1)) by (unfold expOK in *;(clear - A4 Ex a d i;lia)).
 assert (C:(capK ka<=tokJ ka i (S d+1))%Z).
 { replace (S d+1) with (2+d) by lia. exact (proj2 En). }
 exact (plan_seriesW ka _ _ v i (S d) g K B D Ct Sl H Exp Pay C).
Qed.
End lin3h96_series.

Module lin3h96_walk.
Import Individual62 lin3e105_skel lin3e111_marg lin3e35_kap lin3e707_cost lin3e108_l1s lin3e709_body lin3e709_stage lin3f10_stage lin3e707_train
 lin3e707_token lin3f10_guard lin3f10_train lin3f12_gap lin3e93_sweep lin3e714_reserve lin3f13_dead.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition afterR r k (b:bool) q c :=
 if b then snugR r k K1 0 q c else snugR r k KE 1 q c.
Theorem gap_trainR r k b w xs g s :
 rOK r -> 3<=k -> 65<=w -> w+length xs+1<=lin3e707_train.ceiling k ->
 Forall (broad k) xs -> broad k g -> leaving_r r k b w s ->
 exists d,vtrain s (xs++[g])=Some d /\
 afterR r k b (w+length xs+(if b then 0 else 1)) (resM b xs g) d.
Proof.
 intros R0 K Q C B D L.
 destruct b;cbn [afterR leaving_r resM] in *.
 - destruct (large_scale k K) as (A & P & H).
   pose proof (small_cost (P0K k) w ltac:(lia) ltac:(unfold lin3e707_train.ceiling in C;lia)).
   destruct xs as [|x xs].
   + destruct D as (U & V).
     destruct (unwrap_r r (p4 (PK k)) 1 w s g R0 ltac:(lia) ltac:(lia) L ltac:(lia) V) as (a & E & F).
     change (snugR r k K1 0 w (4+rN g mod 2) a) in F.
     exists a. cbn [app vtrain length]. rewrite E. split;[reflexivity|].
     replace (w+0+0) with w by lia. exact F.
   + inversion B as [|? ? (U & V) T];subst.
     destruct (unwrap_r r (p4 (PK k)) 1 w s x R0 ltac:(lia) ltac:(lia) L ltac:(lia) V) as (a & E & F).
     change (snugR r k K1 0 w (4+rN x mod 2) a) in F.
     cbn [app vtrain length] in C |- *. rewrite E.
     destruct (broad_train_r r k K1 0 _ _ R0 K ltac:(discriminate) T D w _ _ ltac:(lia) ltac:(lia) F) as (d & Y & Z).
     replace (w+S (length xs)+0) with (w+length xs+1) by lia.
     exists d;auto.
 - destruct (broad_train_r r k KE 1 _ _ R0 K ltac:(discriminate) B D w _ _ ltac:(lia) C L) as (d & Y & Z).
   exists d;auto.
Qed.
Definition deadR r Y (b:bool) q c :=
 if b then margin r Y KE 1 q c else margin r Y KV 1 q c.
Theorem dead_liftR r k b q c g Y s :
 rOK r -> rOK (r+1) -> 3<=k -> 64<=q -> q+PK k+1<=lin3e707_train.ceiling k -> (c=2 \/ c=4) ->
 (64<=Y)%Z -> (lin3xs6_rel.liftR r (Y) (q+PK k)) ->
 (BQ (q+PK k)<=Z.of_N g<=64*Y)%Z -> afterR r k b q c s ->
 exists d,vobj s (view k (OFull (g,[])))=Some d /\
 deadR (r+1) Y b (q+PK k+(if b then 2 else 3)) (rN g) d.
Proof.
 intros R0 R1 K Q C Cc Y0 Lf (Lo & Hi) F.
 destruct (large_scale k K) as (P & A & B).
 assert (P1:1<=PK k<=PK k) by (unfold PK;lia).
 assert (X0:(0<=p4 (PK k))%Z) by lia.
 unfold view. cbn [vobj core lastG].
 destruct b;unfold afterR in F;unfold deadR.
 - destruct (units_any r k K1 0 q c s (PK k) R0 K ltac:(discriminate) P1 Q Cc F) as (a & E & G1).
   rewrite E. replace (q+PK k+2) with (2+(q+PK k)) by lia.
   pose proof (lift_reserve r _ Y _ _ _ _ _ ltac:(unfold rOK in R0;lia) X0 ltac:(lia) Lf G1) as G2.
   apply (end_r (r+1)%Z) with (k:=K1) (h:=0) (q:=q+PK k);try assumption;try discriminate;try lia;reflexivity.
 - destruct (units_any r k KE 1 q c s (PK k) R0 K ltac:(discriminate) P1 Q Cc F) as (a & E & G1).
   rewrite E. replace (q+PK k+3) with (3+(q+PK k)) by lia.
   pose proof (lift_reserve r _ Y _ _ _ _ _ ltac:(unfold rOK in R0;lia) X0 ltac:(lia) Lf G1) as G2.
   apply (end_r (r+1)%Z) with (k:=KE) (h:=1) (q:=q+PK k);try assumption;try discriminate;try lia;reflexivity.
Qed.
End lin3h96_walk.

Module lin3f80_f12_child.
Import lin3e221_loop lin3k_phi lin3b2_rle lin3e37_lean lin3e108_l1s lin3e137_cnt lin3e35_kap lin3e700_space lin3e787_stop lin3e478_moves lin3e705_end
 lin3e706_single lin3e706_join lin3e709_walk lin3e331_unit lin3e332_append lin3f01_site lin3f01_guard lin3f02_site lin3e707_token lin3e707_train
 lin3e112_join lin3f10_guard lin3f10_entry lin3f11_walk lin3f11_child lin3f12_gap.
Local Opaque lin3f01_enter.trailIndex lin3f01_trail.headFits lin3e699_pin.measured.
Theorem child_gap n q rear h a t g R Fb :
 let m:=S n in let k:=level n in let u:=turnsLeft m h in
 let b:=lastSide false u in
 7<=k -> k mod 4=0 -> partialSpace n q -> 2*(18+4*q)+12<=cntA m false ->
 chooseStop k q=CrossFour -> tailArith k q CrossFour ->
 tailData n q rear CrossFour h a t g R -> (L6K k<=g)%N ->
 exists d w c obj len,
  lin3f79_base.StepOKL (scE m Fb) obj len d /\ afterM 17 k b w c d /\
  (c=2 \/ b=true /\ c=4) /\
  w+2+(if b then 2 else 0)=PK k+4+u*(PK k+3)+t+offM false u /\
  2*PK k+5<=w /\
  incoming m (tailSeed m+1) (trlG k g (finalPlan n h)) (rearRuns n h a t g R) 0inf
   =obj (den R 0inf).
Proof.
 intros m k u b K7 K4 Room Room2 Stop Ar TD Pay.
 destruct (four_single n K4) as (Ev & Lc). fold m in Ev,Lc.
 destruct (four_series n q rear h a t g R Room Room2 Stop Ar TD Pay) as (Ser & T1 & Sm).
 fold m k u in Ser,Sm.
 assert (Hg:g=N.of_nat (6*Lp (PK k))).
 { destruct TD as (_ & s & mm & _ & TDm). cbv zeta in TDm. tauto. }
 pose proof (count_small n) as Cs. fold m k in Cs.
 assert (K:3<=k) by lia.
 destruct (child_entry m Fb ltac:(unfold k,level in K7;unfold m;lia) Ev Lc) as (d0 & P & D0).
 change (S m+2) with k in P,D0.
 assert (Ts:tailSeed m=1) by (unfold tailSeed;rewrite Ev,Lc;reflexivity).
 rewrite Ts in *.
 destruct (large_scale k K) as (Big & _).
 assert (R0:rOK 17) by (unfold rOK;lia).
 assert (OM:offM false u<=2) by (unfold offM;destruct (Nat.even u);lia).
 assert (C:PK k+4+u*(PK k+3)+t+1+offM false u<=lin3e707_train.ceiling k+(1+1)).
 { unfold PK,lin3e707_train.ceiling. rewrite Nat.pow_2_r.
   assert (u<=P0K k) by lia. assert (t<=P0K k) by lia.
   pose proof (Nat.mul_le_mono_r _ _ (2*P0K k+2+3) H). nia. }
 destruct (lin3f80_f12_size.series_walkS 17 k g t _ u _ R0 K Ser false (PK k+4) d0
   ltac:(unfold PK;lia) C D0) as (d1 & w & xs & obj & len & Step & Lv & W0 & Bx & _ & I & Eq).
 fold b in Lv.
 assert (PKb:422<=PK k) by (unfold PK;lia).
 destruct (gap_six 17 k b w xs d1 R0 K ltac:(lia) ltac:(lia) Bx Lv) as (d & V & Af).
 rewrite <-Hg in V.
 pose proof (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ (lin3f79_base.vtrainC_okL _ _ _ P)
   (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ Step (lin3f79_base.vtrainC_okL _ _ _ V))) as Run.
 exists d. do 4 eexists. split;[exact Run|]. split;[exact Af|].
 split.
 { unfold resM. rewrite (proj2 (last_gap k K)). destruct b;[destruct xs|];auto. }
 split;[destruct b;lia|]. split;[destruct b;lia|].
 assert (J:finalPlan n h<>[]).
 { unfold finalPlan. intro X. apply (f_equal (@length _)) in X.
   rewrite plan_length in X. discriminate. }
 unfold incoming,rearRuns. fold k. change (S m+2) with k.
 rewrite (reset_G k g _ J),(Eq R),!markers. reflexivity.
Qed.
End lin3f80_f12_child.
