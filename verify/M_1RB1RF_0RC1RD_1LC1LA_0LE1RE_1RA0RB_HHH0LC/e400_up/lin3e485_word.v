From Coq Require Import List Arith Lia NArith ZArith Bool.
From BusyCoq Require Import Individual62.
From L3 Require Import lin3k_phi lin3b1_jump lin3s7_blk lin3r20_round lin3r20_jumpc lin3e9_unit lin3e9_inv lin3e22_climb lin3e35_kap lin3e35_wok.
Import ListNotations.
From L3 Require Import lin3e36_res lin3e485_digits lin3e485_slack.
Local Open Scope N_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition digits d m := prefix_word d m [pB;pD].
Lemma last_word d m : lastP (digits d m)=pD.
Proof.
 unfold digits,prefix_word.
 assert (H:altT [pB;pD] m <> []) by (apply altT_ne;discriminate).
 induction (lead d) as [|x v IH].
 - cbn [app]. rewrite altT_last by discriminate. reflexivity.
 - cbn [app]. rewrite lastP_cons by (destruct v;[exact H|discriminate]). exact IH.
Qed.
Lemma out_word d m : removelast (digits d m)++[pC;pC]=prefix_word d m [pB;pC;pC].
Proof.
 unfold digits,prefix_word.
 rewrite removelast_app by (apply altT_ne;discriminate).
 rewrite <-app_assoc,altT_rl by discriminate. rewrite altT_app. reflexivity.
Qed.
Lemma prefix_len d m t : length (prefix_word d m t)=(d+5+(2*m+length t))%nat.
Proof. unfold prefix_word. rewrite length_app,lead_length,altT_len. reflexivity. Qed.
Lemma prefix_space ka d m t l s :
 (10<=ka)%nat -> (d+2*m=ka)%nat -> (2<=length t)%nat ->
 okS t=Some(l,s) -> 3<=s ->
 exists a b, okS (prefix_word d m t)=Some(a,b) /\ N.of_nat (PK ka)<=b.
Proof.
 intros K E L T B. destruct (okS_alt t l s T m) as (v & A & D).
 destruct (prefix_slack d _ _ _ A ltac:(lia)) as (a & b & U & W).
 exists a,b. split;[exact U|].
 fold (prefix_word d m t) in W. rewrite prefix_len in W.
 assert (R:exists x,(d+5+(2*m+length t)-1=S (S (S (ka-1+x))))%nat).
 { exists (length t+2)%nat. lia. }
 destruct R as [x Eq]. rewrite Eq,!LpN_S in W. clear Eq.
 assert (G:LpN (ka-1)<=LpN (ka-1+x)).
 { clear W. induction x as [|x IH];[rewrite Nat.add_0_r;lia|].
   rewrite Nat.add_succ_r,LpN_S. lia. }
 unfold PK,P0K,lK. lia.
Qed.
Theorem prefix_accept ka d m :
 (10<=ka)%nat -> (d+2*m=ka)%nat ->
 let h:=(ka+7)%nat in
 Wok (PK ka) h ((AP (PK ka)+1-Z.of_N (Tv (digits d m))) mod mZ h)%Z=true.
Proof.
 intros K E h. assert (K3:(3<=ka)%nat) by lia.
 assert (L:length (digits d m)=h)
   by (unfold digits,h;rewrite prefix_len;cbn [length];lia).
 assert (D:NF (digits d m)).
 { unfold digits,prefix_word. apply NF_app. split;[apply lead_nf|].
   apply altT_NF. repeat constructor. }
 assert (M:(Z.of_N (Tv (digits d m)) mod 4=0)%Z).
 { rewrite <-N2Z.inj_0. change 4%Z with (Z.of_N 4). rewrite <-N2Z.inj_mod,Tv_mod4. reflexivity. }
 assert (R:(0<=Z.of_N (Tv (digits d m))<mZ h)%Z).
 { pose proof (Tv_ub (digits d m)) as T. rewrite L in T. unfold mZ.
   change 4%Z with (Z.of_N 4). rewrite <-nat_N_Z,<-N2Z.inj_pow. lia. }
 destruct (Ym_c _ _ h (APmod4 ka K3) M R) as (X & Y).
 destruct (prefix_space ka d m [pB;pD] 21 7 K E ltac:(cbn;lia) eq_refl ltac:(lia)) as (a & b & A & B).
 destruct (prefix_space ka d m [pB;pC;pC] 85 32 K E ltac:(cbn;lia) eq_refl ltac:(lia)) as (f & g & F & G).
 apply (Wok_word _ _ _ (digits d m) a b f g).
 - unfold h. lia.
 - unfold h,PK,P0K. pose proof (lK_lin ka K3). lia.
 - exact X.
 - rewrite Y,N2Z.id. reflexivity.
 - exact D.
 - exact L.
 - apply last_word.
 - exact A.
 - rewrite out_word. exact F.
 - lia.
 - lia.
Qed.
