From BusyCoq Require BB62 Helper TM.
From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3k_phi lin3d25_train lin3w_wipe lin3d27_death lin3e107_cfold lin3e136_gap.
Import ListNotations.
From L3 Require Import lin3c3_marker lin3e51_wake lin3e38_lvk lin3e50_btrain lin3e82_tok lin3e197_turn lin3e197_dash lin3e12_place lin3e203_ret lin3e209_supply lin3e213_train lin3e359_turn lin3e359_end lin3e359_walk lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition debtR q V := (V+p4 (S q)+8*Z.of_nat (Lp (q-1))+8)%Z.
Definition remR q V g := Z.to_nat (Z.of_nat g-debtR q V).
Definition trainE q h r :=
 [S0]^^(6*Lp (q-1)) *> trainR (dts (q-1)) (Db *> [S0]^^h *> r).
Lemma pay_down q V b g :
 10<=q -> (12*Z.of_nat q<=V-Z.of_nat b /\ V<=p4 (S q))%Z ->
 (power q<=Z.of_nat g)%Z ->
 b+12*q<=g /\ (0<=debtR q V<=power q)%Z /\
 (0<=gdead q (V-Z.of_nat g))%Z.
Proof.
 intros H A G. unfold power in G |- *. rewrite <-p4_eq in G |- *.
 replace (q+3) with (S (S (S q))) in G |- * by lia.
 rewrite !base_scale in G |- *.
 pose proof (p4_Lp (q-1)) as L. replace (S (q-1)) with q in L by lia.
 pose proof (lin3e38_lvk.p4_lin q ltac:(lia)) as Q. rewrite <-p4_eq in Q.
 unfold gdead,debtR. rewrite fourS in A,G |- *. lia.
Qed.
Theorem regular_return p J W G g : 10<=p -> windowV p J ->
 Rep (K1,[],tsize p,tailV p J) W G ->
 let q:=next_size p in let V:=returnV p J in
 (power q<=Z.of_nat g)%Z ->
 (0<=debtR q V<=power q)%Z /\
 forall l j r, exists v,
 (Z.of_nat v=Z.of_nat (j+cl K1 [] W+N.to_nat G+fee p)+V+p4 (S q)-4*Z.of_nat q-3)%Z /\
 (p4 (S q)<=Z.of_nat v)%Z /\
 cfgK K1 [] W l j ([S0]^^(N.to_nat G) *> trainR (dtr (wide p-1))
   (mk6 *> [S0]^^6 *> Ddeath *> [S0]^^g *> r)) -[tm]->*
 lin3w_wipe.CHr l [2;v] [Tp] (trainE q (remR q V g) r).
Proof.
 intros H A M q V R.
 destruct (finish_regular _ _ _ _ H A M) as (Bounds & Run).
 set (b:=finishPay p) in *. fold q V in Bounds,Run.
 assert (Q:10<=q) by (unfold q,next_size,end_size;lia).
 destruct (pay_down q V b g Q Bounds R) as (GB & D & OK).
 split;[exact D|]. intros l j r.
 destruct (Run l j ([S0]^^(g-b) *> r)) as (X & N & n & P & Cost & T).
 assert (F:Rep (KE,[0],q,(V-Z.of_nat g)%Z) X (N.of_nat (N.to_nat N+(g-b)))).
 { destruct P as (NE & L & HH & E). split;[exact NE|]. split;[exact L|]. split;[exact HH|]. lia. }
 destruct (death_E 0 q _ _ _ ltac:(lia) F ltac:(lia) ltac:(lia) OK l n r) as (v & Path & Out).
 exists v. split;[lia|]. split;[lia|].
 replace g with (b+(g-b)) at 1 by lia. rewrite zsplit.
 eapply evstep_trans;[exact T|]. rewrite Nat2N.id,zsplit in Path.
 unfold trainE,remR,debtR. unfold gdead in Path.
 replace (Z.of_nat g-(V+p4 (S q)+8*Z.of_nat (Lp (q-1))+8))%Z with
   (-(V-Z.of_nat g)-p4 (S q)-8*Z.of_nat (Lp (q-1))-8)%Z by ring. exact Path.
Qed.
