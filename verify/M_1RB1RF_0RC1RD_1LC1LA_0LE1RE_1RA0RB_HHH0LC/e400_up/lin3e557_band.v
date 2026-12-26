From L3 Require lin3e259_index lin3e38_fin lin3e504_hist lin3e504_update lin3e505_pay lin3e530_ledger lin3e546_gate lin3e546_order lin3e549_bounds.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e530_ledger.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e259_index lin3e504_hist lin3e504_update lin3e505_pay lin3e546_gate lin3e38_fin lin3e549_bounds lin3e546_order.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e525_tick.lastPaid lin3e257_div.token exitPay lin3e257_gate.outR.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Transparent lin3e257_gate.outR.
Local Open Scope Z_scope.
Local Opaque lin3e257_gate.outR.
Local Open Scope Z_scope.
Local Opaque lin3e39_inst.lam3 lin3e39_inst.kap3K.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque inputAt.
From L3 Require Import lin3e504_hist.
Local Open Scope Z_scope.
Local Transparent inputAt lin3e257_exit.exitR.
Local Open Scope Z_scope.
Local Opaque lin3e39_inst.lam3 lin3e39_inst.kap3K.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Lemma actual_range ka q m R :
 (6<=ka)%nat -> (q<=R)%nat -> rootLimit ka R -> m=markerAt 2 q ->
 0<=exitPay ka q m<=M2K ka.
Proof.
 intros K Q L M. pose proof (dated_bounds _ _ _ _ K Q L M) as B.
 unfold passAt in B. rewrite starting_at in B by exact K. exact B.
Qed.
Definition gateRange ka (d:nat) :=
 let y:=exitPay ka in
 0<=y (2*d)%nat d /\
 0<=y (2*d+1)%nat (S d)<=y (2*d+3)%nat (S (S d)) /\
 y (2*d+1)%nat (S d)<=M2K ka /\
 0<=y (2*d+2)%nat (S d)<=M2K ka /\
 0<=y (2*d+3)%nat (S (S d))<=M2K ka.
Lemma at_four ka d :
 (6<=ka)%nat -> rootLimit ka (2*d+3) -> gateRange ka d.
Proof.
 intros K L.
 assert (B:forall q m,(q<=2*d+3)%nat -> m=markerAt 2 q ->
     0<=exitPay ka q m<=M2K ka).
 { intros q m Q M. exact (actual_range _ _ _ _ K Q L M). }
 assert (O:exitPay ka (2*d+1) (S d)<=exitPay ka (2*d+3) (S (S d))).
 { rewrite <-!mark_out by exact K. unfold mark. rewrite !written_value by lia.
   eapply Z.le_trans;[apply later_index;[exact K|lia]|].
   eapply Z.le_trans;[apply later_index;[exact K|lia]|].
   replace (S (S (S (2*d+1)))) with (S (2*d+3)) by lia. apply older_index;lia. }
 unfold gateRange. cbv zeta. split.
 - exact (proj1 (B (2*d)%nat d ltac:(lia) ltac:(unfold markerAt;cbn [Nat.sub Nat.add];apply (Nat.div_unique _ _ _ 1);lia))).
 - destruct (B (2*d+1)%nat (S d) ltac:(lia) ltac:(unfold markerAt;cbn [Nat.sub Nat.add];apply (Nat.div_unique _ _ _ 0);lia)).
   split;[split;assumption|]. split;[assumption|]. split;apply B;try lia;unfold markerAt;cbn [Nat.sub Nat.add];[apply (Nat.div_unique _ _ _ 1)|apply (Nat.div_unique _ _ _ 0)];lia.
Qed.
