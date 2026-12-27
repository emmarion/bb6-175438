From L3 Require Import e20_to_ex5_tie e308_factor_to_test e33_to_e115_p10 e450_to_xi2_site e477_to_f03_head e708_to_x04_series e74_to_e196_spill
 e83_to_e89_tokj e89_to_e701_range e92_to_e509_factor.
(* the trail series after a fourth failure *)
From L3 Require Import lin3e221_loop.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith Lia NArith ZArith Bool.
From L3 Require lin3e108_l1s lin3e134_tok lin3e368_origin lin3e36_res lin3e705_end.
Import lin3e37_lean lin3e108_l1s lin3e134_tok lin3e137_cnt lin3e368_origin lin3e36_res lin3e92_inv lin3e83_law lin3e700_space lin3e92_crossz
 lin3f01_enter lin3e478_moves lin3e705_end lin3e705_price lin3f01_tight lin3f11_walk lin3f11_trail lin3e699_pin lin3e705_gate lin3e308_gate
 lin3f01_site.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque trailIndex lin3f01_trail.headFits lin3e699_pin.measured.
Theorem fourth_series n q g :
 let k:=level n in let m:=S n in
 partialSpace n q -> 2*(18+4*q)+12<=cntA m false ->
 lin3e699_pin.fourthFailure k (20+8*(q+2)) (3+2*(q+2)) -> valOKh k (20+8*(q+2)+6) (2+S (S (3+2*(q+2)))) -> (L6K k<=g)%N ->
 seriesW k g (tailWait q) (tailSeed m+1) (turnsLeft m (tailPairs q))
   (trlO k (i0K k+(tailBase k q-2)) (tailWait q) g [] (plan k (tailOffset m) (turnsLeft m (tailPairs q)-1))) /\
 1<=tailWait q /\ 2*tailWait q+2*turnsLeft m (tailPairs q)<=cntA m false+2 /\
 1<=turnsLeft m (tailPairs q) /\
 4<=tailBase k q /\ firstIndex false (tailPairs q)=i0K k+tailBase k q /\ 2*tailPairs q+4<=cntA m false.
Proof.
 intros k m Room Count Lift V Pay.
 destruct (turn_facts n q Room) as (K & J & E & I0 & F & _).
 fold k in K,J,E,I0,F.
 destruct (index_facts k (18+4*q) 4 I0) as (_ & A4 & X & Ei & Ea).
 destruct Lift as (_ & _ & _ & (_ & En) & NoPay).
 unfold tailPairs,tailBase,tailWait in *.
 replace (18+4*S q) with (18+4*q+4) in * by lia.
 set (h:=18+4*q+4) in *. set (a:=pairBase k false (18+4*q)+10) in *.
 set (t:=S (S (3+2*(q+2)))) in *.
 assert (Ea':trailIndex k h=a) by (unfold a;lia).
 rewrite Ea' in A4,X,Ei.
 assert (Ej:i0K k+(a-2)=20+8*(q+2)+6) by lia.
 assert (Exp:expOK (i0K k+(a-2)) (2+t)).
 { rewrite Ej. exact (valOKh_exp k K _ _ V). }
 assert (P160:(2^pK k<=160*Yq k (i0K k+(a-2)) (2+t))%Z).
 { rewrite Ej. pose proof (proj2 (merge_amount k (20+8*(q+2)+6) t K V)) as M.
   unfold lin3e308_gate.amount in M.
   destruct (Z_lt_le_dec (160*Yq k (20+8*(q+2)+6) (2+t)) (2^pK k)) as [Lt|Le];[exfalso;exact (NoPay (M Lt))|exact Le]. }
 rewrite <-Ej in En.
 assert (N:2*h+4<=cntA m false) by (unfold h;(clear - Count m;lia)).
 assert (M:m+3=k) by (unfold m,k,level;lia).
 destruct (turns_spec m h N) as (Up & L).
 set (u:=turnsLeft m h) in *.
 assert (Z:cntA m false=i0K k+a+2*u+leftCount m)
   by (unfold firstIndex,origin in X;lia).
 assert (T1:1<=t) by (unfold t;(clear - A4 I0 J a k;lia)).
 assert (Sm:2*t+2*u<=cntA m false+2) by (unfold t;lia).
 set (i:=i0K k+(a-2)) in *.
 pose proof (align_last m i u ltac:(unfold i;(clear - A4 Ei J L a h i k m u;lia))) as H. rewrite M in H.
 destruct (seed_cases m) as (B & D). rewrite M in D.
 assert (Pos:(0<2^pK k)%Z) by (apply Z.pow_pos_nonneg;unfold pK;lia).
 split;[|split;[exact T1|split;[exact Sm|split;[exact Up|split;[exact A4|split;[exact X|exact N]]]]]].
 clearbody u. destruct u as [|v];[lia|]. replace (S v-1) with v by (clear - A4 a;lia).
 assert (Tight:(2^pK k<=1280*Yq k i (2+t))%Z) by lia.
 pose proof (count_tight k i t _ _ v B D Exp H Tight) as Ct.
 assert (Sl:firstCount k (tailOffset m) (tailSeed m) v+2<=t).
 { unfold firstCount. exact (count_room k i t _ _ v B D T1 Exp H P160). }
 assert (Ex1:expOK i (t+1)) by (unfold expOK in *;(clear - A4 Ei I0 J T1 a i k t;lia)).
 assert (C:(capK k<=tokJ k i (t+1))%Z).
 { assert (E2:(0<=lin3e134_tok.expZ i (2+t))%Z) by (unfold lin3e134_tok.expZ,expOK in *;lia).
   pose proof (proj1 (lin3e134_tok.cross_Y k ltac:(clear - K k;lia) i (2+t) ltac:(clear - T1 t;lia) E2) En) as Y2.
   pose proof (lin3e134_tok.Yq_j1 k K i (t+1) ltac:(clear - T1 t;lia)
     ltac:(unfold lin3e134_tok.expZ,expOK in *;(clear - A4 Ei I0 J T1 a i k t;lia))) as J1.
   apply (proj2 (lin3e134_tok.cross_Y k ltac:(clear - K k;lia) i (t+1) ltac:(clear - T1 t;lia)
     ltac:(unfold lin3e134_tok.expZ,expOK in *;(clear - Ex1 i t;lia)))).
   replace (S (t+1)) with (2+t) in J1 by lia. clear - A4 J1 P160 Y2 a i k t;lia. }
 exact (plan_seriesW k _ _ v i t g K B D Ct (or_introl Sl) H Ex1 Pay C).
Qed.
