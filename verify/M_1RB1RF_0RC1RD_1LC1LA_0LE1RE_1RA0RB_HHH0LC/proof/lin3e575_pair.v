From L3 Require Import e15_to_e17_bval e9_to_e16_pi.
From Coq Require Import Arith List Lia NArith ZArith Bool.
From BusyCoq Require Import Individual62.
From L3 Require lin3k_phi lin3s7_blk lin3e9_inv.
Import lin3k_phi lin3s7_blk lin3r20_jumpc lin3e9_inv lin3e17_abs.
Import ListNotations.
Local Open Scope N_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma improve v :
 valW (v++[pDp])<=valW (v++[pD]) /\ Tv (v++[pDp])=Tv (v++[pD]).
Proof.
 induction v as [|x v [H E]];[split;reflexivity || discriminate|].
 cbn [app valW Tv]. rewrite !app_length,E. split;[apply N.add_le_mono_l;exact H|reflexivity].
Qed.
Lemma improved_ok v :
 okW (v++[pD]) -> okW (v++[pDp]).
Proof.
 induction v as [|x v IH];[intros;split;[exact I|reflexivity]|].
 intros [V W]. split;[apply IH;exact V|].
 destruct x;try exact I;try solve [apply app_eq_nil in W;destruct W as [_ F];discriminate].
 pose proof (proj1 (improve v)). rewrite app_length in W |- *. cbn [length] in W |- *. lia.
Qed.
Lemma count_suffix z h : (2<=h)%nat -> z mod 64=28 ->
 exists v, length v=(h-2)%nat /\
   lowW z h=v++[pC;pA] /\ lowW (z+4) h=v++[pB;pD].
Proof.
 intros H Z0. set (a:=(h-2)%nat).
 exists (lowW (z/16) a). split;[apply lowW_length|].
 replace h with (a+2)%nat by (unfold a;lia).
 rewrite !lowW_app. change (4^N.of_nat 2) with 16.
 rewrite (lowW_mod z 2),(lowW_mod (z+4) 2).
 change (4^N.of_nat 3) with 64. rewrite Z0.
 pose proof (N.div_mod z 64 ltac:(lia)).
 assert (R:(z+4) mod 64=32) by (symmetry;apply (N.mod_unique _ _ (z/64));lia).
 rewrite R. split;[reflexivity|].
 rewrite (lowW_div4 a ((z+4)/16)),(lowW_div4 a (z/16)).
 rewrite !N.Div0.div_div. change (16*4) with 64.
 replace ((z+4)/64) with (z/64) by (apply (N.div_unique _ _ _ 32);lia). reflexivity.
Qed.
