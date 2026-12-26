From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_tow lin3e38_up lin3e11_inv.
Import ListNotations.
From L3 Require Import lin3e316_cross lin3e259_shape lin3e223_place lin3e221_loop lin3e259_block lin3e283_live lin3e257_measured lin3e323_land lin3e263_age lin3e283_age lin3e283_scheme lin3e338_six.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma older_row n N l Rt v A z Q top c :
 let ka:=level n in let d:=lowD ka v in
 let xs:=rsOf (hd ([],0%N,None,None) (rows_at [d] z Q (currentR ka A Q) top)) in
 DatedInv n N l Rt [d] A z Q top c ->
 length xs=countAt (source z) Q /\ valid_writes d xs /\ Firstd d (currentR ka A Q) xs.
Proof.
 intros ka d xs [X [T [F R]]]. unfold xs,ka. clear R.
 destruct (rows_at [d] z Q (currentR (level n) A Q) top) as [|st t];[contradiction|].
 pose proof (proj2 (proj2 (proj1 X))) as M. rewrite marker_brief in M.
 refine (conj M (conj _ (proj2 F))).
 destruct (proj1 (proj1 T)) as (U & B & G & P).
 destruct (bottom_ledger ka v ltac:(unfold ka,level;lia)) as (_ & _ & L & _).
 refine (conj U (conj _ (conj G P))).
 eapply Forall_impl;[|exact B]. intros x H. cbv beta in H. exact (conj (proj1 H) (Z.le_trans _ _ _ (proj2 H) L)).
Qed.
Definition first_three := gapsOf (upperP 5) (skipn 101 (rsOf entry_row)).
Local Opaque currentR valid_writes Firstd entry_row.
