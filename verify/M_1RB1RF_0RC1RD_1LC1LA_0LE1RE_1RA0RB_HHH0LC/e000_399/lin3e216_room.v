From BusyCoq Require BB62 Helper TM.
From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3t_round lin3e17_any lin3b1_jump lin3e35_cst lin3e82_word lin3e107_cfold lin3e136_gap.
Import ListNotations.
From L3 Require Import lin3e17_val lin3e190_merge lin3e38_lvk lin3e212_upper lin3e197_turn lin3e197_bounds lin3e197_dash lin3e200_size lin3e201_law lin3e51_wakef lin3e203_parent lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition frozenLen t := length (fzBL (front t) 0)+1+needed t.
Lemma frozen_bound t : 20<=t ->
 (Z.of_nat (frozenLen t)<=8*p4 (front t))%Z.
Proof.
 intro H. destruct (layout _ H) as (_ & Y & _ & E & F).
 unfold frozenLen,fzBL. rewrite !length_app,flat_len,E,!lpow_length.
 cbn [rl rtl length] in F |- *.
 pose proof (p4_Lp (front t-1)) as L.
 replace (S (front t-1)) with (front t) in L by (unfold front;lia).
 pose proof (lin3e38_lvk.p4_lin (front t) ltac:(unfold front;lia)) as R.
 rewrite <-p4_eq in R. assert (20<=front t) by (unfold front;lia). lia.
Qed.
Lemma compare_p4 p q : p<=q -> (p4 p<=p4 q)%Z.
Proof. intros. rewrite !p4_eq. apply Z.pow_le_mono_r;lia. Qed.
Lemma span_limit p G : 5<=p -> permit p G ->
 (Z.of_nat (span p G)<=16*p4 (S p))%Z.
Proof.
 intros HP H. destruct (shrink_info _ _ H) as (_ & _ & S1).
 pose proof H as (P & _).
 destruct (W0_facts p ltac:(lia)) as (_ & L & _).
 pose proof (Ew_ub (W0 p)) as E. rewrite L,<-p4_eq in E.
 pose proof (lin3e35_cst.cellsW_le (W0 p)) as C. rewrite L in C.
 pose proof (lin3e38_lvk.p4_lin (S p) ltac:(lia)) as R. rewrite <-p4_eq in R.
 pose proof (train_cost (dtsN (p-1))) as T. rewrite dtsN_length in T.
 pose proof (sum_bound (p-1)) as U.
 pose proof (compare_p4 (p-1) (S p) ltac:(lia)) as A. rewrite p4_eq in A at 1.
 unfold span. rewrite <-dts_dtsN,trainL_len,cl_P by (discriminate || reflexivity).
 cbn [hc tlen kT tc length]. rewrite L. lia.
Qed.
Lemma full_limit t p G gd W n :
 20<=t -> wide p=4*t+7 -> permit p G -> out_spec p G W n ->
 (Z.of_nat gd<=afterE p G)%Z ->
 (Z.of_nat (span p G+gd+frozenLen t)<=p4 (S (sizeV t)))%Z.
Proof.
 intros H M A (L & E & _) D.
 pose proof (span_limit p G ltac:(unfold wide in M;lia) A).
 pose proof (Ew_ub W) as X. rewrite L,E,<-p4_eq in X.
 pose proof (frozen_bound t H).
 pose proof (compare_p4 (front t) (S (wide p)) ltac:(unfold front;lia)).
 pose proof (compare_p4 (S p) (S (wide p)) ltac:(unfold wide;lia)).
 pose proof (compare_p4 (S (S (S (S (wide p))))) (S (sizeV t)) ltac:(unfold sizeV;lia)) as J.
 rewrite !base_scale in J. lia.
Qed.
Lemma frozen_mass t g X m W n :
 (forall l r,
 cfgR l m (regP [0] X) (tc t1 *> [S0]^^2 *> fzB (front t) ([S1] *> [S0]^^(needed t+g) *> r)) -[tm]->*
 cfgK KV [0] W l n ([S0]^^g *> r)) ->
 n+cl KV [0] W=full K1 [0] X m 2+frozenLen t.
Proof.
 intro R.
 pose proof (conserve_K K1 [0] X m
   ([S0]^^2 ++ fzBL (front t) 0 ++ [S1] ++ [S0]^^(needed t+g))
   KV [0] W n ([S0]^^g)) as T.
 assert (P:n+cl KV [0] W+length ([S0]^^g)=
 m+cl K1 [0] X+length ([S0]^^2 ++ fzBL (front t) 0 ++ [S1] ++ [S0]^^(needed t+g))).
 { apply T. intros l r. rewrite !Str_app_assoc,<-fzB_L. apply R. }
 rewrite !length_app,!lpow_length in P. unfold full,frozenLen. cbn [length] in P. lia.
Qed.
