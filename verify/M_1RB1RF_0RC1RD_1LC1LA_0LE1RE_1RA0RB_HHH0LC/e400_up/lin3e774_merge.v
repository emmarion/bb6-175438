From BusyCoq Require BB62 Helper TM.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3t_round lin3k_phi lin3b1_jump lin3d25_train lin3d28_dd lin3r20_round lin3r20_jumpc lin3e9_unit lin3e15_psi lin3e17_word lin3e17_val lin3e17_ddj lin3e22_climb lin3e22_aend lin3e27_merge.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e774_tail lin3e20_zone lin3e767_cross lin3e767_merge.
Local Open Scope N_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque KR.
From L3 Require Import lin3e774_cost.
Local Open Scope Z_scope.
Definition merges p s n G i m :=
 (i<LpN (PEof p))%N /\ forall g l rr, (4100<=g)%N ->
 cfgR l (N.to_nat n) (enc (phiO (S p) (N.to_nat s)))
    (tc t1 *> [S0]^^(N.to_nat G) *> trainR (map N.to_nat (dtsN p)) (Dd *> [S0]^^(N.to_nat g) *> rr)) -[tm]->+
 cfgR l (N.to_nat m) (enc (fst (phiFN (FE (PEof p) tE) i))) (tc tE *> [S0]^^(N.to_nat (g-4)) *> rr).
Theorem finish_train p h a b G x w :
 (2<=h)%nat -> (3*h<=p)%nat -> (4*N.of_nat (2*p+1)+7<=4^N.of_nat h)%N ->
 contactData p x G a b -> okG w -> length w=S p -> (1<=idx w)%N ->
 (idx w+LpN (S p)+1=a)%N -> Ev w=Z.of_N (bOf (S p) a)+Cw (S p) true ->
 through h (S p) p w G ->
 exists i m,merges p a b G i m /\ costData p x i m.
Proof.
 intros H P Size Data K L I A E (u & W & N & Form & Ok & Len & Id & Val & Run).
 destruct (Run 0inf (N.to_nat b) 0inf) as (v & C & _). rewrite N2Nat.id in C.
 pose proof (count_end p a b G x w W (N.of_nat v) ltac:(lia) Data K L A E Val C) as End.
 assert (Big:(62<=N.of_nat v)%N).
 { pose proof (cellsW_le3 W) as R. rewrite Len in R. rewrite absQ_G in C by lia.
   pose proof (qK_ge (p-1)) as F. pose proof (p4_le h (p-1)%nat ltac:(lia)) as B.
   clear -R F B C Size H P. lia. }
 subst W.
 destruct (tail_run p h false u v 4100 0inf 0inf H Size N Len Big ltac:(clear;lia))
   as (Nu & Lu & Ku & _).
 set (Zf:=wEof false (u++repCA (h-1))).
 exists (idx Zf),(N.of_nat v+9)%N.
 split;[|exact (cost_end p x _ _ ltac:(lia) Nu Lu Ku End)].
 split.
 - pose proof (proj1 (proj2 (okG_blk _ Ku))) as R.
   rewrite wE_length in R. unfold PEof. replace (2*p+4)%nat with (length (u++repCA (h-1))+6)%nat by lia. exact R.
 - intros g l rr Hg. destruct (Run l (N.to_nat b) (Dd *> [S0]^^(N.to_nat g) *> rr)) as (j & Price & Path).
   assert (J:j=v) by (clear -Price C;lia). subst j.
   destruct (reg_phi _ true _ K L I) as [R _].
   assert (D:stOf (S p) true (idx w)=a).
   { unfold stOf,offR. cbn [isOdd levF regN N.eqb Pos.eqb]. lia. }
   rewrite D,(proj1 (phiFN_O _ _)) in R. rewrite R.
   eapply evstep_progress_trans;[exact Path|].
   exact (proj2 (proj2 (proj2 (tail_run p h false u v g l rr H Size N Len Big Hg)))).
Qed.
