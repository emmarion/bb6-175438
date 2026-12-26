From L3 Require lin3e108_l1s lin3e134_tok lin3e137_cnt lin3e221_blocks lin3e221_full lin3e221_loop lin3e224_class lin3e308_gate lin3e308_test lin3e368_origin lin3e36_res lin3e37_lean lin3e478_moves lin3e700_space lin3e705_end lin3e705_price lin3e83_law lin3e92_crossz lin3e92_inv lin3f01_enter lin3f01_site lin3f01_tight lin3f11_trail lin3f11_walk.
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
From L3 Require Import lin3e37_lean lin3e108_l1s lin3e134_tok lin3e137_cnt lin3e221_full lin3e221_blocks lin3e308_gate lin3e308_test lin3e368_origin lin3e36_res lin3e92_inv lin3e83_law lin3e700_space lin3e705_end lin3e92_crossz lin3e224_class lin3f01_tight lin3f01_enter lin3f01_site.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque trailIndex lin3f01_trail.headFits lin3e699_pin.measured.
From L3 Require Import lin3e478_moves lin3e705_end lin3e705_price lin3f01_tight lin3f11_walk lin3f11_trail lin3e308_gate lin3f01_site.
Local Open Scope nat_scope.
Theorem short_series n q g :
 let k:=level n in let m:=S n in let i:=20+8*(q+2) in let t0:=S (3+2*(q+2)) in let t:=S t0 in
 let h:=18+4*q+2 in let a:=trailIndex k h in let u:=turnsLeft m h in
 partialSpace n q -> 2*(18+4*q)+12<=cntA m false ->
 enables k (i+2) t0 -> ~mergeOK k (i+2) t0 -> (L6K k<=g)%N ->
 seriesW k g t (tailSeed m+1) u (trlO k (i0K k+(a-2)) t g [] (plan k (tailOffset m) (u-1))) /\
 1<=u /\ 2*t+2*u<=cntA m false+4 /\ 4<=a /\ firstIndex false h=i0K k+a /\ 2*h+4<=cntA m false.
Proof.
 intros k m i0 t0 t h a u Room Count [_ En] NoPay Pay.
 destruct (turn_facts n q Room) as (K & J & E & I0 & F & _).
 fold k in K,J,E,I0,F.
 destruct (index_facts k (18+4*q) 2 I0) as (_ & A4 & X & Ei & Ea).
 fold h a in A4,X,Ei,Ea.
 pose proof (four_valid _ _ _ E) as V0. rewrite J in V0.
 assert (V:valOKh k (i0+2) (2+t0)) by (apply V0;unfold t0;lia).
 assert (Ej:i0K k+(a-2)=i0+2) by (unfold i0;lia).
 assert (Exp0:expOK (i0+2) (2+t0)) by exact (valOKh_exp k K _ _ V).
 assert (Exp:expOK (i0K k+(a-2)) (2+t)).
 { rewrite Ej. unfold largeExp in E. rewrite J in E. unfold expOK,i0,t,t0. lia. }
 assert (P160:(2^pK k<=160*Yq k (i0+2) (2+t0))%Z).
 { pose proof (proj2 (merge_amount k (i0+2) t0 K V)) as M.
   unfold lin3e308_gate.amount in M.
   destruct (Z_lt_le_dec (160*Yq k (i0+2) (2+t0)) (2^pK k)) as [Lt|Le];[exfalso;exact (NoPay (M Lt))|exact Le]. }
 assert (Pos:(0<2^pK k)%Z) by (apply Z.pow_pos_nonneg;unfold pK;lia).
 pose proof (lin3e134_tok.Yq_j1 k K (i0+2) (2+t0) ltac:(lia)
   ltac:(rewrite Ej in Exp;unfold lin3e134_tok.expZ;unfold expOK in Exp;unfold t in Exp;lia)) as Y1.
 change (S (2+t0)) with (2+t) in Y1.
 assert (P2:(2^pK k<=160*Yq k (i0K k+(a-2)) (2+t))%Z) by (rewrite Ej;lia).
 assert (N:2*h+4<=cntA m false) by (unfold h;lia).
 assert (M:m+3=k) by (unfold m,k,level;lia).
 destruct (turns_spec m h N) as (Up & L).
 fold u in Up,L.
 assert (Z:cntA m false=i0K k+a+2*u+leftCount m)
   by (unfold firstIndex,origin in X;lia).
 assert (T1:1<=t) by (unfold t;lia).
 assert (Sm:2*t+2*u<=cntA m false+4) by (unfold t,t0,h in *;lia).
 assert (C0:(capK k<=tokJ k (i0K k+(a-2)) (2+t0))%Z) by (rewrite Ej;exact En).
 set (i:=i0K k+(a-2)) in *.
 pose proof (align_last m i u ltac:(unfold i;lia)) as H. rewrite M in H.
 destruct (seed_cases m) as (B & D). rewrite M in D.
 split;[|split;[exact Up|split;[exact Sm|split;[exact A4|split;[exact X|exact N]]]]].
 clearbody u. destruct u as [|v];[lia|]. replace (S v-1) with v by lia.
 assert (Tight:(2^pK k<=1280*Yq k i (2+t))%Z) by lia.
 pose proof (count_tight k i t _ _ v B D Exp H Tight) as Ct.
 assert (Sl:firstCount k (tailOffset m) (tailSeed m) v+2<=t).
 { unfold firstCount. exact (count_room k i t _ _ v B D T1 Exp H P2). }
 assert (Ex1:expOK i (t+1)) by (unfold expOK in *;lia).
 assert (C:(capK k<=tokJ k i (t+1))%Z).
 { replace (t+1) with (2+t0) by (unfold t;lia). exact C0. }
 exact (plan_seriesW k _ _ v i t g K B D Ct (or_introl Sl) H Ex1 Pay C).
Qed.
