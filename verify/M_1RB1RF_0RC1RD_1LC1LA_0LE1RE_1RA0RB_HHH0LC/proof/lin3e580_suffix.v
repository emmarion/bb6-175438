From L3 Require Import c4_to_r14_win e272_to_e424_suffix e28_to_xs8_can e9_to_e16_pi.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require lin3k_phi lin3s7_blk lin3e19_can.
Import lin3k_phi lin3s7_blk lin3e19_can.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
Local Open Scope N_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition cdB (n j:nat) e :=
 let w:=lowW e j in let v:=firstn (j-2) w in
 (Tv (v++[pC;pDp])+4*N.of_nat n+7 <=? p4 (S j)) && okb (v++[pC;pDp]) &&
 match skipn (j-2) w with [pD;pA] => true | _ => false end.
Lemma cd_low n j e : (j<=n)%nat -> cdB n j e=true ->
 exists u, lowW e n=u++[pD;pA] /\ okW (u++[pC;pDp]).
Proof.
 intros H F. unfold cdB in F. cbv zeta in F. apply andb_prop in F as [F V]. refine (lin3zg_tail.tail_low pD pC n j e _ H _ F);[discriminate|].
 destruct (skipn (j-2) (lowW e j)) as [|[| | | | | ] [|[| | | | | ] [|t q]]]; try discriminate;reflexivity.
Qed.
