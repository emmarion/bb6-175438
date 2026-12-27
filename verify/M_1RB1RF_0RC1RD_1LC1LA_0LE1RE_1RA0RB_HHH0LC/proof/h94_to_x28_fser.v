(* 4 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require Import e105_to_e707_train e115_to_e362_gate e123_to_e707_start e184_to_e227_upper e20_to_ex5_tie e213_to_e221_partial
 e227_to_e335_child e308_factor_to_test e33_to_e115_p10 e477_to_f03_head e499_to_e512_hit e708_to_x04_series e74_to_e196_spill e83_to_e89_tokj
 e84_to_e714_step e89_to_e701_range e92_to_e509_factor e98_to_e130_ind.
From L3 Require lin3h94_tail.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3h94_fold.
Import lin3e221_loop lin3e36_res lin3e92_inv lin3e108_l1s lin3e137_cnt lin3e368_origin lin3e478_moves lin3e96_ind lin3h94_tail.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition finalPlanO o n h := plan (level n) (tailOffsetO o (S n)) (turnsLeftO o (S n) h-1).
Definition rearRunsO o n h a t g R :=
 let k:=level n in let i:=i0K k+(a-2) in
 runsL k (trlO k i t g [] (finalPlanO o n h)) R.
Lemma stack_eqO o m :
 cntA m o+origin o=i0K (S m+2)+nnL m+1.
Proof.
 pose proof (kL_ge m). pose proof (Nat.Div0.mul_div_le (S m+2) 2).
 unfold nnL,cntA,i0K. unfold kL in *. destruct o;cbn [origin];destruct (Nat.even m);lia.
Qed.
Lemma terminal_indexO o n h a :
 let m:=S n in let k:=level n in
 firstIndex o h=i0K k+a -> 2*h+4<=cntA m o -> leftCountO o m=1 ->
 a+2*turnsLeftO o m h=nnL m.
Proof.
 intros m k H C One. destruct (turns_specO o m h C) as (_ & T).
 pose proof (stack_eqO o m) as Z. change (cntA m o+origin o=i0K k+nnL m+1) in Z.
 unfold firstIndex in *. lia.
Qed.
Lemma final_expO o m :
 let k:=S m+2 in
 Nat.even m=true -> leftCountO o m=1 ->
 expOK (i0K k+(nnL m-2)) (tailSeedO o m+1+1).
Proof.
 intros k E One. pose proof (kL_ge m).
 pose proof (Nat.Div0.mul_div_le k 2).
 unfold tailSeedO. rewrite E,One.
 unfold expOK,nnL,k,i0K in *. rewrite E.
 unfold kL in *. lia.
Qed.
Lemma left_line m : Nat.even m=true -> Nat.even (kL m)=true -> leftCountO true m=1.
Proof.
 intros E K. unfold leftCountO,cntA. rewrite E.
 destruct (Nat.even (kL m-1)) eqn:D;[|reflexivity]. exfalso.
 apply Nat.even_spec in D. destruct D as [x Dx]. apply Nat.even_spec in K. destruct K as [y Ky].
 pose proof (kL_ge m). lia.
Qed.
Lemma slot_line o ka Q : lin3h05_origin.first_dateO o ka<=Q ->
 let h:=S (lin3h05_origin.pairsO o Q) in firstIndex o h=i0K ka+trailIndexO ka o h.
Proof.
 intros L h. apply lin3h05_origin.correct_dateO in L.
 unfold h,trailIndexO,pairBase,firstIndex,lin3h05_origin.pairsO,i0K.
 pose proof (Nat.Div0.mul_div_le ka 2). destruct o;cbn [origin] in *;lia.
Qed.
End lin3h94_fold.

Module lin3h94_lead.
Import lin3e35_kap lin3e83_law lin3e89_tokj lin3e92_crossz lin3e92_inv lin3e707_token lin3e36_res lin3e96_ind lin3e137_cnt lin3e478_seed lin3e130_ind
 lin3e707_train lin3e707_lead lin3e93_sweep lin3e707_start lin3h94_tail lin3h94_fold.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma terminal_capO o m :
 let k:=S m+2 in let i:=i0K k+(nnL m-2) in
 Nat.even m=true -> leftCountO o m=1 ->
 expOK i 4 /\ (capK k<=tokJ k i 4)%Z.
Proof.
 intros k i E L. pose proof (final_expO o m E L) as D. cbv zeta in D.
 unfold tailSeedO in D. rewrite E,L in D.
 change (expOK i 4) in D. split;[assumption|].
 destruct (seed_casesO o m) as (_ & T).
 unfold tailSeedO in T. rewrite E,L in T.
 pose proof (stack_eqO o m) as H. fold k in H.
 assert (N:2<=nnL m).
 { unfold nnL. pose proof (kL_ge m). pose proof (Nat.Div0.mul_div_le (S m+2) 2).
   unfold kL,i0K in *. rewrite E. lia. }
 pose proof (align_lastO o m i 0 ltac:(unfold i;lia)) as Z. cbv zeta in Z.
 replace (m+3) with k in T,Z by (unfold k;lia).
 exact (price_fit k i 2 (start_at k (tailOffsetO o m)) ltac:(unfold k;lia) ltac:(lia) D T).
Qed.
Theorem lead_passO o m fb :
 let k:=S m+2 in Nat.even m=true -> leftCountO o m=1 ->
 exists d, vtrain (sEA m fb) (front m)=Some d /\ snug k K1 0 (PK k+7) 2 d.
Proof.
 intros k E L. destruct (init_margin m fb E) as [b B].
 set (i:=i0K k+(nnL m-2)).
 destruct (terminal_capO o m E L) as (X & T). fold k i in X,T.
 assert (A:3<=k) by (unfold k;lia).
 destruct (mark_price k i 4 A ltac:(lia) X T) as (H & _).
 pose proof (tokJ_anti k i 3 4 ltac:(lia) ltac:(lia) ltac:(unfold expOK in X;lia)) as J.
 destruct (mark_price k i 3 A ltac:(lia) ltac:(unfold expOK in *;lia) ltac:(lia)) as (G & _).
 destruct (last_gap k A) as (D & R).
 pose proof (proj1 (large_scale k A)) as Q.
 assert (Y:Forall (broad k) [mark k i 3;mark k i 4]) by (constructor;[exact G|constructor;[exact H|constructor]]).
 destruct (broad_train k K1 0 _ _ A ltac:(discriminate) Y D (PK k+4) b _
   ltac:(unfold PK;lia) ltac:(cbn [length];unfold PK,ceiling;rewrite Nat.pow_2_r;nia) B)
    as (d & F & U).
 rewrite R in U. cbn [length] in U.
 replace (PK k+4+2+1) with (PK k+7) in U by lia.
 exists d. exact (conj F U).
Qed.
End lin3h94_lead.

Module lin3x07_fser.
Import lin3e221_loop lin3e37_lean lin3e108_l1s lin3e134_tok lin3e137_cnt lin3e221_full lin3e221_blocks lin3e308_gate lin3e368_origin lin3e36_res
 lin3e92_inv lin3e83_law lin3e92_crossz lin3e705_price lin3f01_tight lin3f11_walk lin3f11_trail lin3h94_tail lin3h94_fold lin3h05_origin
 lin3e224_class lin3e227_relay.
Local Opaque lin3f01_enter.trailIndex lin3e699_pin.measured.
Theorem series_liftO o n Q g :
 let ka:=level n in let m:=S n in let k:=pairsO o Q in
 let j:=nextEight (indexO o Q+8) in let d:=twoExtra (S (S (countO o Q))) in
 let h:=S (S (S (S k))) in let t:=S (S d) in
 let a:=trailIndexO ka o h in let u:=turnsLeftO o m h in
 let i:=i0K ka+(a-2) in
 first_dateO o ka<=Q -> 2*k+12<=cntA m o ->
 enables ka (j+6) t -> ~mergeOK ka (j+6) t -> valOKh ka (j+6) (2+t) -> (L6K ka<=g)%N ->
 (seriesW ka g t (tailSeedO o m+1) u (trlO ka i t g [] (finalPlanO o n h)) /\
  1<=u /\ 2*t+2*u<=cntA m o+2 /\ i=j+6) /\
 (4<=a /\ firstIndex o h=i0K ka+a /\ expOK i (2+t) /\ (2^pK ka<=160*Yq ka i (2+t))%Z).
Proof.
 intros ka m k j d h t a u i L Room2 [_ En] NoPay V Pay.
 assert (K:3<=ka) by (unfold ka,level;lia).
 assert (Og:origin o<=1) by (destruct o;cbn [origin];lia).
 assert (Facts:4<=a /\ firstIndex o h=i0K ka+a /\ i=j+6 /\ 2*t<=firstIndex o h+2).
 { apply correct_dateO in L.
   unfold i,a,t,trailIndexO,pairBase,firstIndex,h,k,pairsO,j,nextEight,indexO,i0K,d,twoExtra,countO.
   pose proof (Nat.Div0.mul_div_le ka 2). (clear - H K L Og ka; lia). }
 destruct Facts as (A4 & X & Ei & Td).
 assert (Lg:largeExp ka j d).
 { apply correct_dateO in L. unfold largeExp,j,d,nextEight,twoExtra,indexO,countO. (clear - A4 L Og a ka; lia). }
 unfold largeExp in Lg.
 assert (Ex:expOK i (2+t)) by (unfold expOK,t;lia).
 assert (P2:(2^pK ka<=160*Yq ka i (2+t))%Z).
 { rewrite Ei. pose proof (proj2 (merge_amount ka (j+6) t K V)) as M.
   unfold lin3e308_gate.amount in M.
   destruct (Z_lt_le_dec (160*Yq ka (j+6) (2+t)) (2^pK ka)) as [Lt|Le];[exfalso;exact (NoPay (M Lt))|exact Le]. }
 assert (Pos:(0<2^pK ka)%Z) by (apply Z.pow_pos_nonneg;unfold pK;lia).
 split;[|exact (conj A4 (conj X (conj Ex P2)))].
 assert (N:2*h+4<=cntA m o) by (unfold h;lia).
 assert (M:m+3=ka) by (unfold m,ka,level;lia).
 destruct (turns_specO o m h N) as (U & Lc). fold u in U,Lc.
 assert (Z:cntA m o+origin o=i0K ka+a+2*u+leftCountO o m) by (unfold firstIndex in X;lia).
 pose proof (align_lastO o m i u ltac:(unfold i;(clear - A4 Z a ka m u; lia))) as H. rewrite M in H.
 destruct (seed_casesO o m) as (B & D). rewrite M in D.
 split;[|split;[exact U|split;[unfold firstIndex in *;lia|exact Ei]]].
 unfold finalPlanO. fold m ka u.
 destruct u as [|v] eqn:Eu;[(clear - U i ka m t; lia)|]. replace (S v-1) with v by (clear - A4 a;lia).
 assert (Tight:(2^pK ka<=1280*Yq ka i (2+t))%Z) by lia.
 pose proof (count_tight ka i t _ _ v B D Ex H Tight) as Ct.
 assert (Sl:firstCount ka (tailOffsetO o m) (tailSeedO o m) v+2<=t).
 { unfold firstCount. exact (count_room ka i t _ _ v B D ltac:(unfold t;lia) Ex H P2). }
 assert (Ex1:expOK i (t+1)) by (unfold expOK in *;lia).
 assert (C:(capK ka<=tokJ ka i (t+1))%Z).
 { assert (E2:(0<=lin3e134_tok.expZ i (2+t))%Z) by (unfold lin3e134_tok.expZ,expOK in *;(clear - Ex i t;lia)).
   rewrite <-Ei in En.
   pose proof (proj1 (lin3e134_tok.cross_Y ka ltac:(clear - K ka;lia) i (2+t) ltac:(clear - t;lia) E2) En) as Y2.
   pose proof (lin3e134_tok.Yq_j1 ka K i (t+1) ltac:(clear - A4 a d t;lia)
     ltac:(unfold lin3e134_tok.expZ,expOK in *;(clear - A4 Ei Lg M a d i j ka m t;lia))) as J1.
   apply (proj2 (lin3e134_tok.cross_Y ka ltac:(clear - K ka;lia) i (t+1) ltac:(clear - A4 a d t;lia)
     ltac:(unfold lin3e134_tok.expZ,expOK in *;(clear - Ex1 i t;lia)))).
   replace (S (t+1)) with (2+t) in J1 by lia. lia. }
 exact (plan_seriesW ka _ _ v i t g K B D Ct (or_introl Sl) H Ex1 Pay C).
Qed.
End lin3x07_fser.

Module lin3x28_fser.
Import lin3e221_loop lin3e37_lean lin3e108_l1s lin3e134_tok lin3e137_cnt lin3e221_full lin3e221_blocks lin3e308_gate lin3e308_test lin3e368_origin
 lin3e36_res lin3e92_inv lin3e83_law lin3e92_crossz lin3e705_price lin3f01_tight lin3f11_walk lin3f11_trail lin3h94_tail lin3h94_fold lin3h05_origin
 lin3e224_class lin3e227_relay.
Local Opaque lin3f01_enter.trailIndex lin3e699_pin.measured.
Theorem series_fullO o n Q g :
 let ka:=level n in let m:=S n in let k:=pairsO o Q in
 let j:=nextEight (indexO o Q+8) in let d:=twoExtra (S (S (countO o Q))) in
 let h:=S (S k) in let t:=S d in
 let a:=trailIndexO ka o h in let u:=turnsLeftO o m h in
 let i:=i0K ka+(a-2) in
 first_dateO o ka<=Q -> 2*k+12<=cntA m o ->
 enables ka (j+2) t -> ~mergeOK ka (j+2) t -> (L6K ka<=g)%N ->
 (seriesW ka g t (tailSeedO o m+1) u (trlO ka i t g [] (finalPlanO o n h)) /\
  1<=u /\ 2*t+2*u<=cntA m o+2 /\ i=j+2) /\
 (4<=a /\ firstIndex o h=i0K ka+a /\ expOK i (2+t) /\ (2^pK ka<=160*Yq ka i (2+t))%Z) /\ valOKh ka (j+2) (2+t).
Proof.
 intros ka m k j d h t a u i L Room2 [_ En] NoPay Pay.
 assert (K:3<=ka) by (unfold ka,level;lia).
 assert (Og:origin o<=1) by (destruct o;cbn [origin];lia).
 assert (Facts:4<=a /\ firstIndex o h=i0K ka+a /\ i=j+2 /\ 2*t<=firstIndex o h+2).
 { apply correct_dateO in L.
   unfold i,a,t,trailIndexO,pairBase,firstIndex,h,k,pairsO,j,nextEight,indexO,i0K,d,twoExtra,countO.
   pose proof (Nat.Div0.mul_div_le ka 2). clear - H K L Og ka;lia. }
 destruct Facts as (A4 & X & Ei & Td).
 assert (Lg:largeExp ka j d).
 { apply correct_dateO in L. unfold largeExp,j,d,nextEight,twoExtra,indexO,countO. lia. }
 pose proof (four_valid _ _ _ Lg) as V0.
 assert (V:valOKh ka (j+2) (2+t)) by (apply V0;unfold t;lia).
 unfold largeExp in Lg.
 assert (Ex:expOK i (2+t)) by (unfold expOK,t;lia).
 assert (P2:(2^pK ka<=160*Yq ka i (2+t))%Z).
 { rewrite Ei. pose proof (proj2 (merge_amount ka (j+2) t K V)) as M.
   unfold lin3e308_gate.amount in M.
   destruct (Z_lt_le_dec (160*Yq ka (j+2) (2+t)) (2^pK ka)) as [Lt|Le];[exfalso;exact (NoPay (M Lt))|exact Le]. }
 assert (Pos:(0<2^pK ka)%Z) by (apply Z.pow_pos_nonneg;unfold pK;lia).
 split;[|split;[exact (conj A4 (conj X (conj Ex P2)))|exact V]].
 assert (N:2*h+4<=cntA m o) by (unfold h;lia).
 assert (M:m+3=ka) by (unfold m,ka,level;lia).
 destruct (turns_specO o m h N) as (U & Lc). fold u in U,Lc.
 assert (Z:cntA m o+origin o=i0K ka+a+2*u+leftCountO o m) by (unfold firstIndex in X;lia).
 pose proof (align_lastO o m i u ltac:(unfold i;lia)) as H. rewrite M in H.
 destruct (seed_casesO o m) as (B & D). rewrite M in D.
 split;[|split;[exact U|split;[unfold firstIndex in *;lia|exact Ei]]].
 unfold finalPlanO. fold m ka u.
 destruct u as [|v] eqn:Eu;[(clear - U i ka m t;lia)|]. replace (S v-1) with v by lia.
 assert (Tight:(2^pK ka<=1280*Yq ka i (2+t))%Z) by (clear - A4 P2 Pos a i ka t;lia).
 pose proof (count_tight ka i t _ _ v B D Ex H Tight) as Ct.
 assert (Sl:firstCount ka (tailOffsetO o m) (tailSeedO o m) v+2<=t).
 { unfold firstCount. exact (count_room ka i t _ _ v B D ltac:(unfold t;(clear - d;lia)) Ex H P2). }
 assert (Ex1:expOK i (t+1)) by (unfold expOK in *;lia).
 assert (C:(capK ka<=tokJ ka i (t+1))%Z).
 { rewrite <-Ei in En.
   assert (E2:(0<=lin3e134_tok.expZ i (2+t))%Z) by (unfold lin3e134_tok.expZ,expOK in *;lia).
   pose proof (proj1 (lin3e134_tok.cross_Y ka ltac:(clear - K ka;lia) i (2+t) ltac:(clear - t;lia) E2) En) as Y2.
   pose proof (lin3e134_tok.Yq_j1 ka K i (t+1) ltac:(clear - A4 Sl a ka m t;lia)
     ltac:(unfold lin3e134_tok.expZ,expOK in *;(clear - A4 Ei Lg M Sl a d i j ka m t;lia))) as J1.
   apply (proj2 (lin3e134_tok.cross_Y ka ltac:(clear - K ka;lia) i (t+1) ltac:(clear - A4 Sl a ka m t;lia)
     ltac:(unfold lin3e134_tok.expZ,expOK in *;(clear - Ex1 i t;lia)))).
   replace (S (t+1)) with (2+t) in J1 by lia. lia. }
 exact (plan_seriesW ka _ _ v i t g K B D Ct (or_introl Sl) H Ex1 Pay C).
Qed.
End lin3x28_fser.
