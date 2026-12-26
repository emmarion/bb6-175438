From Coq Require Import List Arith Lia NArith ZArith Bool.
From BusyCoq Require Import Individual62.
From L3 Require Import lin3k_phi lin3b1_jump lin3s7_blk lin3r20_round lin3r20_jumpc lin3e9_unit lin3e9_inv lin3e22_climb lin3e35_kap.
Import ListNotations.
From L3 Require Import lin3e92_crossz lin3e35_wok lin3e493_head lin3e493_slack.
Local Open Scope N_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma last_word p m : lastP (digit p m)=pD.
Proof.
 unfold digit,body.
 assert (H:altT [pB;pD] m <> []) by (apply altT_ne;discriminate).
 induction p as [|x v IH].
 - cbn [app]. rewrite altT_last by discriminate. reflexivity.
 - cbn [app]. rewrite lastP_cons by (destruct v;[exact H|discriminate]). exact IH.
Qed.
Lemma out_word p m : removelast (digit p m)++[pC;pC]=body p m [pB;pC;pC].
Proof.
 unfold digit,body.
 rewrite removelast_app by (apply altT_ne;discriminate).
 rewrite <-app_assoc,altT_rl by discriminate. rewrite altT_app. reflexivity.
Qed.
Lemma prefix_space ka j d q p m t l s : prefix_ok j d q p -> (3<=m)%nat ->
 (10<=ka)%nat -> (d+2*m=ka)%nat -> (2<=length t)%nat ->
 okS t=Some(l,s) -> 4<=s ->
 exists a b, okS (body p m t)=Some(a,b) /\ N.of_nat (PK ka)<=b.
Proof.
 intros A M K E L T B. destruct (accept_body _ _ _ _ m _ _ _ A M T) as (a & b & U & W).
 exists a,b. split;[exact U|].
 rewrite (plen _ _ _ _ _ _ A) in W. pose proof (proj1 A) as Rq.
 assert (R:exists x,(d+q-2+(2*m+length t)-1=S (S (S (ka-1+x))))%nat).
 { exists (length t+q-5)%nat. lia. }
 destruct R as [x Eq]. rewrite Eq,!LpN_S in W. clear Eq.
 assert (G:LpN (ka-1)<=LpN (ka-1+x)).
 { clear W. induction x as [|x IH];[rewrite Nat.add_0_r;lia|].
   rewrite Nat.add_succ_r,LpN_S. lia. }
 unfold PK,P0K,lK. lia.
Qed.
Theorem prefix_accept ka j d q p m : prefix_ok j d q p -> (3<=m)%nat ->
 (10<=ka)%nat -> (d+2*m=ka)%nat ->
 let h:=(ka+q)%nat in
 Wok (PK ka) h ((AP (PK ka)+1-Z.of_N (Tv (digit p m))) mod mZ h)%Z=true.
Proof.
 intros A U K E h. pose proof (proj1 A) as Rq. assert (K3:(3<=ka)%nat) by lia.
 assert (L:length (digit p m)=h)
   by (unfold digit,h;rewrite (plen _ _ _ _ _ _ A);cbn [length];lia).
 assert (D:NF (digit p m)).
 { unfold digit,body. apply NF_app. split;[exact (proj1 (proj2 (proj2 A)))|].
   apply altT_NF. repeat constructor. }
 assert (M:(Z.of_N (Tv (digit p m)) mod 4=0)%Z).
 { rewrite <-N2Z.inj_0. change 4%Z with (Z.of_N 4). rewrite <-N2Z.inj_mod,Tv_mod4. reflexivity. }
 assert (R:(0<=Z.of_N (Tv (digit p m))<mZ h)%Z).
 { pose proof (Tv_ub (digit p m)) as T. rewrite L in T. unfold mZ.
   change 4%Z with (Z.of_N 4). rewrite <-nat_N_Z,<-N2Z.inj_pow. lia. }
 destruct (Ym_c _ _ h (APmod4 ka K3) M R) as (X & Y).
 destruct (prefix_space ka j d q p m [pB;pD] 21 7 A U K E ltac:(cbn;lia) eq_refl ltac:(lia)) as (a & b & AA & B).
 destruct (prefix_space ka j d q p m [pB;pC;pC] 85 32 A U K E ltac:(cbn;lia) eq_refl ltac:(lia)) as (f & g & F & G).
 apply (Wok_word _ _ _ (digit p m) a b f g).
 - unfold h. lia.
 - unfold h,PK,P0K. pose proof (lK_lin ka ltac:(lia)). lia.
 - exact X.
 - rewrite Y,N2Z.id. reflexivity.
 - exact D.
 - exact L.
 - apply last_word.
 - exact AA.
 - rewrite out_word. exact F.
 - lia.
 - lia.
Qed.
