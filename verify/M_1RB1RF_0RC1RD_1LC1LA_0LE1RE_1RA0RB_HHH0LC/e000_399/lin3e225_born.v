From BusyCoq Require BB62 Helper TM.
From L3 Require lin3s_frame.
From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e190_merge.
Import ListNotations.
From L3 Require Import lin3e213_contact lin3e13_turn lin3e220_boundary lin3m2_ahalf lin3e16_child lin3e196_short lin3e196_born lin3c2_coll lin3c2_phi lin3c9_glue lin3t_lang lin3e225_packet lin3d31_child.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition collisionData q d B p A t c :=
 exists W h b L, lin3e196_short.stopped q (value q d) B W t h /\
 birth_cost p c /\ c<=4 /\
 lin3s_frame.psweep [3] (enc (dg W ++ [0]))=Some (2::b::L) /\
 A=c7toks (keyE h) b++L /\ Forall (le 2) A.
Definition childAt p A t g l r :=
 cfgR (ls l (A++[0;3+t])) 2 (enc (phiO p (2*Lp p-2))) ([S0]^^g *> r).
Definition obstruction p g r := WOv (S p) *> [S0]^^g *> r.
Theorem birth_free q d B p rho m y :
 1<=q -> 1<=p -> 12*q<=y -> (12*Z.of_nat q<=value q d)%Z ->
 (rho<=maxSN (evenF q))%N -> debt q rho y=d ->
 mass (evenF q) rho m y=B ->
 exists A t c, collisionData q d B p A t c /\
 forall l g r, 4<=g ->
 scene (evenF q) rho l m y (obstruction p g r) -[tm]->+
 childAt p A t (g-c) l r.
Proof.
 intros Q P Y U J D M.
 destruct (stop_packet _ _ _ _ _ _ Q Y U J D M) as (W & t & h & S0' & R).
 pose proof S0' as (_ & _ & N & _ & _ & H).
 destruct (born _ P) as (c & E & F).
 destruct (freeze_ok W N 3 []) as (b & L & Z0).
 exists (c7toks (keyE h) b++L),t,c. split.
 - exists W,h,b,L. split;[exact S0'|]. split;[exact E|].
   split;[exact F|]. split;[exact Z0|]. split;[reflexivity|].
   pose proof (proj1 (psweep_eqv _ _ (le_n _) [3] (2::b::L) ltac:(repeat constructor) Z0)) as T.
   inversion T; subst. match goal with R0:Forall _ (b::L) |- _ => inversion R0;subst end.
   destruct h as [|[|[|h]]]; cbn [keyE c7toks];repeat (apply Forall_cons;[lia|]);assumption.
 - intros l g r G. eapply evstep_progress_trans;[exact (R l _)|].
   unfold birth_cost in E. rewrite (Vpl_head _ P) in E.
   pose proof (lin3c2_coll7 (keyE h) l t _ _ _ _ _ _ _ _ ([S0]^^(g-c) *> r) Z0 E) as C.
   rewrite frozen_ls',keyE_T,keyE_g in C by lia.
   unfold obstruction,childAt. rewrite WOv_D7,(Vpl_head _ P),<-app_assoc.
   replace g with (c+(g-c)) at 1 by lia. rewrite zeros_split. exact C.
Qed.
