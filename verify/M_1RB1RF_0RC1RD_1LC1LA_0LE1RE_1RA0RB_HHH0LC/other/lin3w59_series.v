From L3 Require lin3e108_l1s lin3e134_tok lin3e137_cnt lin3e221_loop lin3e224_class lin3e308_gate lin3e308_test lin3e368_origin lin3e36_res lin3e37_lean lin3e478_moves lin3e699_pin lin3e700_space lin3e705_end lin3e705_gate lin3e705_price lin3e787_stop lin3e83_law lin3e92_crossz lin3e92_inv lin3f01_enter lin3f01_site lin3f01_tight lin3f11_trail lin3f11_walk.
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
From L3 Require Import lin3e37_lean lin3e108_l1s lin3e134_tok lin3e137_cnt lin3e308_gate lin3e308_test lin3e368_origin lin3e36_res lin3e92_inv lin3e83_law lin3e700_space lin3e705_end lin3e92_crossz lin3e224_class lin3e787_stop lin3f01_tight lin3f01_enter lin3e699_pin lin3f01_site.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque trailIndex lin3f01_trail.headFits measured.
From L3 Require Import lin3e478_moves lin3e705_end lin3e705_price lin3f01_tight lin3f11_walk lin3f11_trail lin3e705_gate lin3e308_gate lin3f01_site.
Local Open Scope nat_scope.
Theorem switch_series n q g :
 let k:=level n in let m:=S n in
 partialSpace n q -> 2*(18+4*q)+12<=cntA m false ->
 stopSpec k (20+8*(q+2)) (3+2*(q+2)) MergeFour -> (L6K k<=g)%N ->
 seriesW k g (S (tailWait q)) (tailSeed m+1) (turnsLeft m (tailPairs q))
   (trlO k (i0K k+(tailBase k q-2)) (S (tailWait q)) g [] (plan k (tailOffset m) (turnsLeft m (tailPairs q)-1))) /\
 1<=S (tailWait q) /\ 2*S (tailWait q)+2*turnsLeft m (tailPairs q)<=cntA m false+2 /\
 1<=turnsLeft m (tailPairs q) /\
 4<=tailBase k q /\ firstIndex false (tailPairs q)=i0K k+tailBase k q /\ 2*tailPairs q+4<=cntA m false.
Proof.
 intros k m Room Count Test Pay.
 destruct (turn_facts n q Room) as (K & J & E & I0 & F & _).
 fold k in K,J,E,I0,F.
 pose proof (four_valid _ _ _ E) as Vf. rewrite J in Vf.
 destruct (index_facts k (18+4*q) 4 I0) as (_ & A4 & X & Ei & Ea).
 cbv beta iota zeta delta [stopSpec fourthFailure] in Test.
 destruct Test as (_ & _ & _ & Four & NoPay).
 assert (V:valOKh k (20+8*(q+2)+6) (2+S (S (3+2*(q+2))))) by (apply Vf;lia).
 assert (Ex3:expOK (20+8*(q+2)+6) (2+S (S (S (3+2*(q+2)))))).
 { unfold largeExp in E. unfold expOK. rewrite J in E. lia. }
 unfold tailPairs,tailBase,tailWait in *.
 replace (18+4*S q) with (18+4*q+4) in * by lia.
 set (h:=18+4*q+4) in *. set (a:=pairBase k false (18+4*q)+10) in *.
 set (t:=S (S (3+2*(q+2)))) in *.
 assert (Ea':trailIndex k h=a) by (unfold a;lia).
 rewrite Ea' in A4,X,Ei.
 assert (Ej:i0K k+(a-2)=20+8*(q+2)+6) by lia.
 assert (Exp:expOK (i0K k+(a-2)) (2+S t)) by (rewrite Ej;exact Ex3).
 assert (P160:(2^pK k<=160*Yq k (20+8*(q+2)+6) (2+t))%Z).
 { pose proof (proj2 (merge_amount k (20+8*(q+2)+6) t K V)) as M.
   unfold lin3e308_gate.amount in M.
   destruct (Z_lt_le_dec (160*Yq k (20+8*(q+2)+6) (2+t)) (2^pK k)) as [Lt|Le];[exfalso;exact (NoPay (M Lt))|exact Le]. }
 pose proof (lin3e134_tok.Yq_j1 k K (20+8*(q+2)+6) (2+t) ltac:(lia)
   ltac:(unfold lin3e134_tok.expZ;unfold expOK in Ex3;unfold t;lia)) as Y1.
 change (S (2+t)) with (2+S t) in Y1.
 assert (P2:(2^pK k<=160*Yq k (i0K k+(a-2)) (2+S t))%Z).
 { rewrite Ej. assert (Pos:(0<=Yq k (20+8*(q+2)+6) (2+t))%Z).
   { pose proof (Z.pow_pos_nonneg 2 (pK k) ltac:(lia) ltac:(unfold pK;lia)). lia. }
   lia. }
 assert (Cap:(capK k<=tokJ k (i0K k+(a-2)) (S t+1))%Z).
 { rewrite Ej. replace (S t+1) with (2+t) by lia. exact (proj2 Four). }
 assert (N:2*h+4<=cntA m false) by (unfold h;lia).
 assert (M:m+3=k) by (unfold m,k,level;lia).
 destruct (turns_spec m h N) as (Up & L).
 set (u:=turnsLeft m h) in *.
 assert (Z:cntA m false=i0K k+a+2*u+leftCount m)
   by (unfold firstIndex,origin in X;lia).
 assert (T1:1<=S t) by lia.
 assert (Sm:2*S t+2*u<=cntA m false+2) by (unfold t;lia).
 set (i:=i0K k+(a-2)) in *.
 pose proof (align_last m i u ltac:(unfold i;lia)) as H. rewrite M in H.
 destruct (seed_cases m) as (B & D). rewrite M in D.
 assert (Pos:(0<2^pK k)%Z) by (apply Z.pow_pos_nonneg;unfold pK;lia).
 split;[|split;[exact T1|split;[exact Sm|split;[exact Up|split;[exact A4|split;[exact X|exact N]]]]]].
 clearbody u. destruct u as [|v];[lia|]. replace (S v-1) with v by lia.
 assert (Tight:(2^pK k<=1280*Yq k i (2+S t))%Z) by lia.
 pose proof (count_tight k i (S t) _ _ v B D Exp H Tight) as Ct.
 assert (Sl:firstCount k (tailOffset m) (tailSeed m) v+2<=S t).
 { unfold firstCount. exact (count_room k i (S t) _ _ v B D T1 Exp H P2). }
 assert (Ex1:expOK i (S t+1)) by (unfold expOK in *;lia).
 exact (plan_seriesW k _ _ v i (S t) g K B D Ct (or_introl Sl) H Ex1 Pay Cap).
Qed.
