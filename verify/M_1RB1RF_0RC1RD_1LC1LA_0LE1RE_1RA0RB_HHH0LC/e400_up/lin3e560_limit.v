From L3 Require lin3e203_ret lin3e213_train lin3e233_mark lin3e279_rows lin3e366_train lin3e38_lvl lin3e41_tow lin3e42_fast lin3e526_stop lin3e529_join lin3e529_rows lin3e560_mass lin3e93_sweep.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e41_tow lin3e42_fast lin3e213_train.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e38_lvl lin3e526_stop lin3e529_join lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e525_tick.lastPaid lin3e257_div.token lin3e505_pay.exitPay lin3e257_gate.outR.
From L3 Require Import lin3e279_rows lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Transparent lin3e257_gate.outR.
From L3 Require Import lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque lin3e257_gate.outR.
From L3 Require Import lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque lin3e39_inst.lam3 lin3e39_inst.kap3K.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque lin3e530_ledger.inputAt.
From L3 Require Import lin3e93_sweep.
Local Open Scope Z_scope.
Local Transparent lin3e530_ledger.inputAt lin3e257_exit.exitR.
From L3 Require Import lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque lin3e39_inst.lam3 lin3e39_inst.kap3K.
From L3 Require Import lin3e233_mark lin3e366_train lin3e529_rows lin3e203_ret lin3e38_lvl lin3e560_mass lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Theorem short_cap k i d ds row ss r e :
 let z:=sizeD (lin3e279_rows.child_size (d::ds)) (e-2) in
 let pr:=quote (d::ds) (row::ss) r e in
 (3<=k)%nat -> dP d=PL k i -> stops d ds row ss r ->
 scales3 (lin3e279_rows.child_size (d::ds)) (e-2) ->
 snd pr<=power z -> fst pr<=80*p4 z.
Proof.
 revert i d row ss r. induction ds as [|f fs IH];intros i d row ss r z pr K E T L M.
 - destruct ss as [|t ts].
   + exact (last_cap d r row e (eq_ind_r RegA (regA_PL k i K) E) T L M).
   + destruct row as [[[rs G] [g|]] [gf|]];try contradiction. exact (False_rect _ (proj2 T)).
 - destruct row as [[[rs G] [g|]] [gf|]];try contradiction.
   destruct ss as [|t ts];[exact (False_rect _ (proj2 T))|].
   destruct T as (_ & D & A).
   assert (U:dP f=PL k (S i)) by (rewrite D,E;reflexivity).
   exact (IH (S i) f t ts _ K U A L M).
Qed.
Theorem short_price k i d ds row ss r e :
 let z:=sizeD (lin3e279_rows.child_size (d::ds)) (e-2) in
 let v:=Z.to_nat (fst (quote (d::ds) (row::ss) r e)) in
 (3<=k)%nat -> dP d=PL k i -> stops d ds row ss r ->
 scales3 (lin3e279_rows.child_size (d::ds)) (e-2) ->
 fundedResult (d::ds) (row::ss) r e ->
 p4 (S z)<=Z.of_nat v<=80*p4 z.
Proof.
 intros z v K E T L [B [_ M]]. pose proof (short_cap _ _ _ _ _ _ _ _ K E T L M) as H.
 fold z in B,H. pose proof (four_pos (S z)). unfold v. rewrite Z2Nat.id by lia. auto.
Qed.
