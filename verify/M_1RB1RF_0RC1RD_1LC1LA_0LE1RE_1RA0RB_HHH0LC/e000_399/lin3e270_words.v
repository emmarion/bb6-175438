From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3k_phi lin3s7_blk lin3r20_jumpc lin3e9_inv lin3e22_climb.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Open Scope N_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma full_value X h :
 X mod 4=0 -> X<4^N.of_nat (S h) -> Tv (lowW X h)=X.
Proof.
 intros M U. pose proof (Tv_lowW X h) as T. rewrite M,N.add_0_r,N.mod_small in T by exact U.
 exact T.
Qed.
Lemma end_pair X h :
 (1<=h)%nat -> (X/4) mod 4=2 ->
 exists u, lowW X h=u++[pB].
Proof.
 destruct h as [|h];[lia|]. intros _ R.
 rewrite <-Nat.add_1_r,lowW_app. eexists. f_equal. rewrite lowW_S.
 change (4^N.of_nat 1) with 4. rewrite R. reflexivity.
Qed.
Lemma out_word X h :
 X mod 4=0 -> X<4^N.of_nat (S h) ->
 lowW (4*X+8) (S h)=lowW X h++[pB].
Proof.
 intros M U. set (w:=lowW X h).
 assert (E:Tv (w++[pB])=4*X+8).
 { rewrite lin3s7_blk.Tv_app. unfold w. rewrite full_value by assumption. reflexivity. }
 assert (L:length (w++[pB])=S h).
 { rewrite length_app. unfold w. rewrite lin3r20_jumpc.lowW_length. cbn. lia. }
 rewrite <-E,<-L at 1. apply lowW_Tv. apply Forall_app. split;[apply NF_lowW|repeat constructor].
Qed.
Lemma landing_shape X h :
 (2<=h)%nat -> X mod 4=0 -> (X/4) mod 4=2 -> X<4^N.of_nat (S h) ->
 let u:=firstn (h-1) (lowW X h) in
 skipn (h-1) (lowW X h)=[pB] /\
 u++[pB]=lowW X h /\ u++[pB;pB]=lowW (4*X+8) (S h).
Proof.
 intros H M R B u. unfold u. rewrite out_word by assumption.
 destruct (end_pair X h ltac:(lia) R) as [v E].
 pose proof (lin3r20_jumpc.lowW_length X h) as L.
 rewrite E in L |- *. rewrite length_app in L. cbn [length] in L.
 replace (h-1)%nat with (length v) by lia. rewrite firstn_app,skipn_app,
    firstn_all,skipn_all,Nat.sub_diag. cbn [app firstn skipn]. rewrite app_nil_r,<-app_assoc. repeat split.
Qed.
