From L3 Require lin3e19_can lin3e489_map.
From Coq Require Import List Arith Lia NArith ZArith Bool.
From BusyCoq Require Import Individual62.
From L3 Require Import lin3k_phi lin3s7_blk lin3r20_jumpc.
Import ListNotations.
From L3 Require Import lin3e485_slack lin3e19_head lin3e28_cert lin3e489_stretch.
Local Open Scope N_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition ends := (list ps * list ps)%type.
Definition grow (a:ends) n := stretch (fst a) (snd a) n.
Definition baseV a := Tv (grow a 0).
Definition slopeV (a:ends) := (3*Tv (fst a)+8)*4^N.of_nat (length (snd a)).
Definition radix n := 4^N.of_nat n.
Definition sizeV (a:ends) := (length (fst a)+length (snd a))%nat.
Lemma grow_len a n : length (grow a n)=(n+sizeV a)%nat.
Proof. unfold grow,sizeV. rewrite stretch_len. lia. Qed.
Lemma grow_value a n :
 3*Tv (grow a n)=3*baseV a+slopeV a*(radix n-1).
Proof.
 unfold grow,baseV,slopeV,radix. unfold grow.
 pose proof (stretch_val (fst a) (snd a) n) as V.
 pose proof (stretch_val (fst a) (snd a) 0) as W.
 change (4^N.of_nat 0) with 1 in W.
 pose proof (lin3e19_can.p4_pos n).
 replace (4^N.of_nat n) with (1+(4^N.of_nat n-1)) in V by lia.
 rewrite N.mul_add_distr_l in V. lia.
Qed.
Definition normalV (a:ends) := forallb nfz (fst a++snd a)=true.
Definition slackV (a:ends) :=
 forallb nfz (fst a)=true /\
 match okS (snd a) with None=>False | Some (_,s)=>loss (fst a)<=s end.
Lemma all_nf xs : forallb nfz xs=true -> NF xs.
Proof. rewrite forallb_forall,<-Forall_forall. exact (fun X=>X). Qed.
Lemma grow_nf a n : normalV a -> NF (grow a n).
Proof.
 intro H. apply all_nf,NF_app in H. apply stretch_nf;tauto.
Qed.
Lemma grow_ok a n : slackV a -> okb (grow a n)=true.
Proof.
 intros [H R]. destruct (okS (snd a)) as [[l s]|] eqn:E;[|contradiction].
 exact (stretch_ok _ _ n _ _ (all_nf _ H) E R).
Qed.
Definition turned (a:ends) : ends :=
 (rpu (plo (List.hd pB (fst a))) (List.tl (fst a)), rpu 1 (snd a)++[pDp]).
Definition turnsV (a:ends) :=
 fst a<>[] /\ lastb (plo (List.hd pB (fst a))) (List.tl (fst a))=1%nat.
Lemma grow_turn a n c :
 turnsV a -> slackV (turned a) ->
 Tv (grow (turned a) n)+c+7<=radix (S (length (grow (turned a) n))) ->
 w3B c (grow a n)=true.
Proof.
 intros [H R] U V. pose proof (grow_ok _ n U) as E.
 unfold grow,turned,stretch in V,E |- *. destruct a as [[|x p] t];[contradiction|].
 cbn [fst snd List.hd List.tl] in R,E,V |- *. cbn [app w3B].
 rewrite rpu_app,R,lin3e489_map.runB,<-!app_assoc,E.
 exact (proj2 (N.leb_le _ _) V).
Qed.
