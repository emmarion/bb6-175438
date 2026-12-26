From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3k_phi lin3d31_child lin3e17_any.
Import ListNotations.
From L3 Require Import lin3e196_short lin3c9_glue lin3s_frame.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition bitN (b:bool) := if b then 1 else 0.
Lemma stk_join D F : lin3k_phi.stk (D++F) = lin3k_phi.stk F ++ lin3k_phi.stk D.
Proof. unfold lin3k_phi.stk. rewrite map_app,rev_app_distr. reflexivity. Qed.
Lemma digits X ci : forall a L b K Y co e, ~In pBp X ->
 lin3s_frame.psweep (a::L) (lin3k_phi.enc (dg X ++ [0])) = Some (2::b::K) ->
 rndc ci X = (Y,co,e) ->
 (b + bitN ci)::K = lin3k_phi.stk (dg Y) ++ (a+bitN co)::L.
Proof.
 induction X as [|x X IH]; intros a L b K Y co e H S R.
 - cbn in S,R. inversion S. inversion R. reflexivity.
 - apply Decidable.not_or in H as [P Q].
   destruct (rndc ci X) as [[W u] v] eqn:M.
   destruct x; try congruence; cbn [rndc] in R; rewrite M in R;
    inversion R; subst Y co e;
    cbn [dg pdig app lin3k_phi.enc dt repeat lin3s_frame.psweep] in S;
    specialize (IH _ _ b K W u v Q S eq_refl);
    rewrite IH; cbn [dg]; rewrite stk_join, <- app_assoc;
    destruct u; cbn [cy pre pinc pdig lin3k_phi.stk map rev app bitN];
    rewrite ?Nat.add_0_r,?Nat.add_1_r; reflexivity.
Qed.
Definition lastP h := match h with 0=>pC | 1=>pD | 2=>lin3k_phi.pA | _=>pB end.
Theorem saved q V B X n h b K :
 stopped q V B X n h -> (0<V)%Z ->
 lin3s_frame.psweep [3] (lin3k_phi.enc (dg X++[0]))=Some (2::b::K) ->
 exists W, length W=S q /\ Ew W=(4*V+4)%Z /\
    c7toks (keyE h) b ++ K = lin3k_phi.stk (1::dg W).
Proof.
 intros (_ & L & P & D & _ & H) U T.
 destruct (rndc (2<=?h) X) as [[Y o] e] eqn:R.
 pose proof (digits _ _ _ _ _ _ _ _ _ P T R) as J.
 destruct (rndc_law _ _ _ _ _ P R) as (M & _ & A & _).
 pose proof (Ew_ub Y) as N. rewrite M in N.
 assert (o=false) by (destruct o,(2<=?h);cbn [b2z] in A;try reflexivity;lia).
 subst o. exists (Y++[lastP h]). split;[rewrite length_app; cbn [length];lia|].
 split.
 - rewrite Ew_app. destruct h as [|[|[|[|h]]]];try lia;
   cbn [length Ew lastP edg Nat.leb b2z] in A |- *;
   change (4^Z.of_nat 1)%Z with 4%Z;lia.
 - rewrite dg_app. change (c7toks (keyE h) b ++ K = lin3k_phi.stk ([1]++(dg Y++dg [lastP h]))).
   rewrite stk_join, stk_join, <- app_assoc. cbn [bitN] in J.
   destruct h as [|[|[|[|h]]]];try lia;
    cbn [lastP dg pdig keyE c7toks lin3k_phi.stk map rev app Nat.leb bitN] in J |- *;
    rewrite ?Nat.add_0_r,?Nat.add_1_r in J; rewrite J; reflexivity.
Qed.
