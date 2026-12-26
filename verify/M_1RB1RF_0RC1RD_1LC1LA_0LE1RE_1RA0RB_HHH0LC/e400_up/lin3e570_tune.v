From L3 Require lin3e257_gate lin3e41_tow lin3e558_chain.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e41_tow lin3e257_gate.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e525_tick.lastPaid lin3e257_div.token lin3e505_pay.exitPay outR.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Transparent outR.
Local Open Scope Z_scope.
Local Opaque outR.
Local Open Scope Z_scope.
Local Opaque lin3e39_inst.lam3 lin3e39_inst.kap3K.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque lin3e530_ledger.inputAt.
Local Open Scope Z_scope.
Local Transparent lin3e530_ledger.inputAt lin3e257_exit.exitR.
Local Open Scope Z_scope.
Local Opaque lin3e39_inst.lam3 lin3e39_inst.kap3K.
From L3 Require Import lin3e558_chain.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque lin3e230_cost.thirdGap lin3e257_div.token lin3e257_div.bill lin3e227_upper.tollL.
From L3 Require Import lin3e558_chain.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Local Opaque lin3e230_cost.thirdGap lin3e257_div.token lin3e257_div.bill.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque lin3e39_inst.lam3 lin3e39_inst.kap3K lin3e271_full.train_cost lin3e288_reserve.save.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque lin3e252_amount.budget4 lin3e39_inst.lamT lin3e39_inst.kapT.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Local Opaque lin3e271_full.train_cost lin3e288_reserve.save lin3e257_div.token lin3e230_cost.thirdGap lin3e257_div.bill.
Local Open Scope nat_scope.
Local Transparent outR.
Definition permits d x g :=
 exists f,LvD f /\ dP f=dP d /\ dlam f=dlam d /\ dkap f=dkap d /\
    dcl f=dcl d /\ dlo f=dlo d /\ dM f=dM d /\ dD0 f=dD0 d /\ lands f x g.
Lemma row_join P f u q n a p z d g v b e w :
 rowActions P f u q a p z d g v -> rowActions P f (u+q) n d g v b e w ->
 rowActions P f u (q+n) a p z b e w.
Proof.
 revert u a p z. induction q as [|q IH];intros u a p z T Y.
 - destruct T as (-> & -> & ->). rewrite Nat.add_0_r in Y. exact Y.
 - destruct T as (c & i & t & V & R).
   exists c,i,t. split;[exact V|]. apply (IH (S u) c i t R).
   replace (S u+q) with (u+S q) by lia. exact Y.
Qed.
