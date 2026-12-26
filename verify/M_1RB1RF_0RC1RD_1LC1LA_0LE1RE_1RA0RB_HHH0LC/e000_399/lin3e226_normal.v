From BusyCoq Require BB62 Helper TM.
From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3t_round lin3k_phi lin3e17_any lin3e136_gap.
Import ListNotations.
From L3 Require Import lin3e17_val lin3e93_hd0 lin3e204_room lin3e204_body lin3e82_tok lin3e48_abse lin3e213_train lin3e214_end lin3e216_room lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition trainInput q p V := (4*p4 q-4-2*V-Z.of_nat (6*Lp p))%Z.
Definition trainResult q p V :=
 (16*absI (trainInput q p V) (dtsN p)+16)%Z.
Definition spanOK q p V :=
 10<=p /\ p+4<=q<=4*p /\ (0<V /\ 2*V<3*p4 q)%Z.
Lemma room_parent q p V :
 spanOK q p V ->
 lin3e204_room.debit q<=6*Lp p /\ (p4 p<=trainInput q p V)%Z.
Proof.
 intros (P & (Q & L) & T & B).
 pose proof (lin3e214_end.scale_square _ P) as M.
 pose proof (p4_Lp p) as X. rewrite fourS in X.
 pose proof (compare_p4 (S (S (S (S p)))) q ltac:(lia)) as A. rewrite !fourS in A.
 unfold lin3e204_room.debit,lin3e204_body.cap,trainInput.
 split;[clear - X P L M;nia|lia].
Qed.
Theorem normal_parent q p V W :
 spanOK q p V -> length W=S q -> (Ew W=4*V+4)%Z ->
 exists Z G k, length Z=q /\ (Ew Z-Z.of_N G=trainInput q p V)%Z /\
 (G mod 4<=2)%N /\
 forall l n r, cfgR l n (lin3k_phi.enc (2::dg W)) ([S0]^^(6*Lp p) *> r) -[tm]->*
 cfgR l (3*k+n) (regU [0] Z) ([S0]^^(N.to_nat G) *> r).
Proof.
 intros H L E. destruct (room_parent _ _ _ H) as (D & R).
 destruct H as (P & Q & T & A).
 destruct (lin3e204_body.stats _ _ _ L E T) as (I & B & M & F).
 rewrite fourS in F. unfold trainInput in R.
 pose proof (four_pos p) as Pos. unfold lin3e204_room.debit in D.
 destruct (finish2c tE _ _ _ (or_introl eq_refl) I B M ltac:(lia) ltac:(lia))
   as (a & Z & k & c & Ha & Ok & Id & Lw & E1 & C & Run).
 pose proof (Ew_ub Z) as Upper. rewrite Lw,<-p4_eq,fourS in Upper.
 rewrite <-p4_eq in E1.
 assert (a=0) by (destruct a;[reflexivity|];replace a with 0 in E1 by lia;lia).
 subst a. set (G:=N.of_nat (6*Lp p-c)).
 assert (Eq:(Ew Z-Z.of_N G=trainInput q p V)%Z) by (unfold trainInput,G;lia).
 exists Z,G,k. split;[exact Lw|]. split;[exact Eq|]. split.
 - unfold trainInput in Eq.
   destruct (Ew4 Z) as (b & Hb).
   pose proof (N.mod_lt G 4 ltac:(lia)) as U.
   pose proof (N.div_mod G 4 ltac:(lia)) as Y.
   apply (f_equal Z.of_N) in Y. rewrite N2Z.inj_add,N2Z.inj_mul in Y.
   change (Z.of_N 4) with 4%Z in Y. clear - Eq Hb U Y. lia.
 - intros l n r. unfold G. rewrite Nat2N.id.
   replace (6*Lp p) with (c+(6*Lp p-c)) at 1 by lia. rewrite zsplit.
   exact (Run l n ([S0]^^(6*Lp p-c) *> r)).
Qed.
