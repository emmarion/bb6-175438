From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3k_phi lin3r14_win lin3s7_blk lin3r20_jumpc lin3e19_can lin3e28_crit.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
Local Open Scope N_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition freezeB (n j:nat) e :=
 let w:=lowW e j in let v:=firstn (j-2) w in
 (Tv (v++[pB;pDp])+4*N.of_nat n+7 <=? p4 (S j)) && okb (v++[pB;pDp]) &&
 match skipn (j-2) w with [pC;pA] => true | _ => false end.
Lemma frozen_low n j e : (j<=n)%nat -> freezeB n j e=true ->
 exists u, lowW e n=u++[pC;pA] /\ okW (u++[pB;pDp]).
Proof.
 intros H F. unfold freezeB in F. cbv zeta in F.
 apply andb_prop in F as [F V]. apply andb_prop in F as [C O].
 apply N.leb_le in C. set (v:=firstn (j-2) (lowW e j)) in *.
 assert (L:lowW e j=v++[pC;pA]).
 { unfold v. rewrite <- (firstn_skipn (j-2) (lowW e j)) at 1.
   destruct (skipn (j-2) (lowW e j)) as [|[| | | | | ] [|[| | | | | ] [|t l]]];
     try discriminate;reflexivity. }
 destruct (lowW_hi (n-j) j e) as [u U]. replace (n-j+j)%nat with n in U by lia.
 pose proof (NF_lowW e n) as T. rewrite U in T.
 exists (u++v). rewrite <- !app_assoc. split;[rewrite <-L;exact U|].
 apply okW_crit2;[exact (proj1 (proj1 (NF_app _ _) T))|exact (okb_ok _ O)|].
 pose proof (sD_NF_bnd _ (NF_lowW e n)) as B.
 rewrite lowW_length,U,L,!sD_app in B. rewrite !sD_app,length_app.
 pose proof (lowW_length e j) as J. rewrite L,length_app in J.
 change (sD [pC;pA]) with 5 in B. change (sD [pB;pDp]) with 4.
 cbn [length] in J |- *. replace (length v+2)%nat with j by lia. lia.
Qed.
