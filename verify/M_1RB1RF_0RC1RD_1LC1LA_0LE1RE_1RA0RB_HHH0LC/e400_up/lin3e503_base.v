From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3k_phi lin3r20_jumpc lin3s7_blk lin3e12_unit2.
From Coq Require Import List Arith Lia NArith ZArith Bool Znumtheory.
Import ListNotations.
From L3 Require Import lin3e12_inv2 lin3e15_cross lin3e503_price.
Local Open Scope N_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition more (o p:option (N*N)) :=
 match o,p with
 | None,_ => True
 | Some (l,v),Some (m,w) => l<=m /\ v<=w
 | _,_ => False
 end.
Lemma more_part d o p : more o p -> more (okG1 (pairOf d) o) (okG1 (pairOf d) p).
Proof.
 destruct o as [[l v]|],p as [[m w]|];cbn [okG1 more];try tauto.
 intros (A & B). unfold pairOf. repeat destruct (_ =? _);cbn [more];try (split;lia).
 destruct (N.leb_spec 1 v), (N.leb_spec 1 w);cbn [more];auto;lia.
Qed.
Lemma follows y b k u v : more (okGS u) (okGS v) ->
 more (okGS (above_base y b k ++ u)) (okGS (above_base y b k ++ v)).
Proof. intro H. induction k;[exact H|apply more_part;exact IHk]. Qed.
Lemma one_test y k :
 let u:=above_base y 3 k in
 (isSome2 (okS (wIn u)) (okS (wOut u))=true <-> solvent y 3 39 k).
Proof.
 intro u. unfold wIn,wOut,u.
 rewrite !ordinary by reflexivity.
 pose proof (follows y 3 k [pB;pD;pDp] [pC;pB;pB;pDp] ltac:(vm_compute;split;discriminate)) as M.
 rewrite <-(enough_iff y 3 39 k [pB;pD;pDp] eq_refl).
 destruct (okGS (above_base y 3 k++[pB;pD;pDp])) as [[l s]|],
   (okGS (above_base y 3 k++[pC;pB;pB;pDp])) as [[r t]|];try reflexivity;contradiction.
Qed.
Lemma base_three y :
 y mod 4=0 -> (lowW y 3=[pB;pD;pD] <-> y mod 256=128).
Proof.
 intro F. split.
 - intro H. pose proof (Tv_lowW y 3) as T. rewrite H,F,N.add_0_r in T. exact (eq_sym T).
 - intro H. rewrite lowW_mod. change (4^N.of_nat 4) with 256. rewrite H. reflexivity.
Qed.
Lemma three_tail y k u :
 tail3 (lowW y (3+k))=Some u ->
 lowW y 3=[pB;pD;pD] /\ u=above_base y 3 k.
Proof.
 intro H. apply tail3_ok in H. unfold wNF in H. rewrite base_split in H.
 apply (f_equal (@rev ps)) in H. rewrite !rev_app_distr in H.
 destruct (lowW y 3) as [|a [|b [|c [|d t]]]] eqn:E;
   pose proof (lowW_length y 3) as L;rewrite E in L;cbn [length] in L;try discriminate.
 cbn [rev app] in H. injection H as A B C D. subst. split;[reflexivity|].
 apply (f_equal (@rev ps)) in D. rewrite !rev_involutive in D. symmetry. exact D.
Qed.
