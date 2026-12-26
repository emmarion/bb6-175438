From BusyCoq Require BB62 Helper TM.
From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3w_wipe lin3e17_any lin3e82_word lin3e107_cfold lin3e136_gap.
Import ListNotations.
From L3 Require Import lin3e136_d1 lin3e197_span lin3e90_inv lin3e38_lvk lin3e121_law lin3e213_train lin3e216_room lin3e226_train lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma train_floor q p V : spanOK q p V ->
 (12*Z.of_nat (trainExit q p) <= trainResult q p V)%Z.
Proof.
 intros (P & (Q & L) & T & B).
 pose proof (lin3e38_lvk.p4_lin p ltac:(lia)) as F. rewrite <-p4_eq in F.
 pose proof (p4_Lp p) as X. rewrite fourS in X.
 pose proof (compare_p4 (S (S (S (S p)))) q ltac:(lia)) as A. rewrite !fourS in A.
 set (c:=(12*Z.of_nat (trainExit q p))%Z).
 assert (I:(p4 p+c<=trainInput q p V)%Z) by (unfold trainInput,c,trainExit;lia).
 rewrite p4_eq in I.
 destruct (AnyE_dts2 p _ 0%N c ltac:(reflexivity || lia) ltac:(unfold c;lia) I) as (_ & Z & _).
 unfold trainResult. unfold c in *. lia.
Qed.
Definition exitCost e E := (E + p4 (S e) + 8*Z.of_nat (Lp (e-1)) + 8)%Z.
Definition exitToken e E X n :=
 (Z.of_nat (n + cl K1 [0%nat] X) + E + p4 (S e) - 4*Z.of_nat e - 4)%Z.
Theorem train_descent e E X g :
 5<=e -> length X=e -> Ew X=E ->
 (12*Z.of_nat e<=E)%Z -> (32*p4 e<=Z.of_nat g)%Z ->
 forall l n r, exists y b,
 cfgR l n (regP [0] X) (tc t1 *> [S0]^^g *> r) -[tm]->+
    lin3w_wipe.CHr l [2;y] [Tp] (lin3e197_span.behind e b r) /\
 Z.of_nat y = exitToken e E X n /\ (p4 e<=Z.of_nat y)%Z /\
 Z.of_nat b=(Z.of_nat g-exitCost e E)%Z /\ (16*p4 e<=Z.of_nat b)%Z.
Proof.
 intros Q L V F H l n r.
 pose proof (Ew_ub X) as U. rewrite L,V,<-p4_eq,fourS in U.
 pose proof (lin3e38_lvk.p4_lin e Q) as P. rewrite <-p4_eq in P.
 pose proof (p4_Lp (e-1)) as A. replace (S (e-1)) with e in A by lia.
 assert (M:(16*p4 e<=Z.of_nat g-exitCost e E)%Z) by (unfold exitCost;rewrite fourS;lia).
 set (I:=(E-Z.of_nat g)%Z).
 assert (T : Rep (K1,[0],e,I) X (N.of_nat g)).
 { split; [intro J; rewrite J in L; cbn in L; lia|].
   split; [exact L|]. split; [reflexivity|]. unfold Eh,I. cbn [hv]. lia. }
 unfold exitCost in M.
 destruct (lin3e136_d1.death_1 0 e _ _ _ ltac:(lia) T ltac:(unfold I;lia) ltac:(lia)
   ltac:(unfold gdead,I;lia) l n r) as (y & R & C).
 rewrite Nat2N.id in R.
 exists y,(Z.to_nat (gdead e I)). split.
 - replace (6*Lp (e-1)+2) with (2+6*Lp (e-1)) in R by lia. exact R.
 - unfold exitToken,I,exitCost,gdead in *. rewrite fourS in *. lia.
Qed.
