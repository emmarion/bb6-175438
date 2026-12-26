From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
Local Open Scope N_scope.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e82_word lin3e116_abs lin3e17_val lin3e213_train lin3e93_sweep lin3e401_first lin3e401_second.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma after_pair q p I : enoughV q p I ->
 bres (pairV q p I)=2%nat /\ p4 p<=pairV q p I.
Proof.
 intro E. pose proof (first_bounds _ _ _ E) as (A & R).
 destruct E as (B & _).
 assert (N:0<=mqZ (Z.of_nat q)) by (unfold mqZ;nia).
 destruct (bres_spec (firstV q p I)) as (u & U & _).
 destruct (bres_spec (pairV q p I)) as (v & V & L).
 unfold pairV,priceV in *. rewrite !fourS in *.
 destruct (bres I) as [|[|[|b]]];cbn [Nat.eqb] in *;lia.
Qed.
Definition outV q p I : sst :=
 (branchK I,branchH I,(p+S q)%nat,trv p (pairV q p I)).
Theorem through_far q p I : enoughV q p I ->
 vtrain (KV,[0%nat],q,I) (dtsN (S (S p)))=Some (outV q p I).
Proof.
 intro E. destruct (after_pair _ _ _ E) as (R & A).
 rewrite !dtsN_S. cbn [vtrain]. rewrite (first_marker _ _ _ E),(next_marker _ _ _ E).
 unfold twoV,outV. destruct p as [|p];[reflexivity|].
 assert (K:branchK I=K1 \/ branchK I=KE).
 { unfold branchK. destruct (Nat.eqb (bres I) 1);auto. }
 rewrite (vtrain_dts _ K _ _ _ _ R).
 rewrite thr_suff;[reflexivity|]. rewrite <-p4_eq. unfold lval,branchH.
 pose proof (four_pos (S p)). destruct (Nat.eqb (bres I) 1);cbn [hv];lia.
Qed.
