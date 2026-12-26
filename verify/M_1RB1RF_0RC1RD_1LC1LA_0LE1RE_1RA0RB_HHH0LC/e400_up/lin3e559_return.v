From L3 Require lin3e281_clear lin3e41_tow lin3e505_step lin3e514_refresh lin3e526_test lin3e540_start lin3e540_touch lin3e544_align lin3e544_head lin3e551_read lin3e558_chain lin3e559_bill.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e41_tow.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e544_head lin3e544_align lin3e505_step lin3e540_touch lin3e540_start lin3e281_clear lin3e551_read.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e525_tick.lastPaid lin3e257_div.token lin3e505_pay.exitPay lin3e257_gate.outR.
From L3 Require Import lin3e544_head.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Transparent lin3e257_gate.outR.
Local Open Scope Z_scope.
Local Opaque lin3e257_gate.outR.
Local Open Scope Z_scope.
Local Opaque lin3e39_inst.lam3 lin3e39_inst.kap3K.
From L3 Require Import lin3e540_start.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque lin3e530_ledger.inputAt.
Local Open Scope Z_scope.
Local Transparent lin3e530_ledger.inputAt lin3e257_exit.exitR.
Local Open Scope Z_scope.
Local Opaque lin3e39_inst.lam3 lin3e39_inst.kap3K.
From L3 Require Import lin3e558_chain lin3e526_test lin3e514_refresh lin3e559_bill.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Lemma single_visible d row r y :
 let z:=zoneT [d] (cleared [d] [row] r y) [] in
 tl z=[] /\ exists m, visible z=(m,(y-2)%N,None,None).
Proof.
 intros z. split;[reflexivity|]. unfold z. cbn [cleared zoneT]. unfold empty_row.
 rewrite visible_row. eexists. reflexivity.
Qed.
Lemma after_short k j :
 6<=k -> openingFour k j ->
 firstReturn k j=line k 4 (refreshed 2 (firstToken k j)) [].
Proof.
 intros K O.
 pose proof (preserve_root _ _ _ _ _ _ _ _ _ K (root_seed k j) O) as R.
 change (rootShape k 4 (firstReturn k j)) in R.
 destruct (single_visible (descriptor k) (requestRow k j) (atDate k 3)
    (Z.to_N (firstValue k j))) as (T & m & Y).
 change (tl (firstReturn k j)=[]) in T.
 change (visible (firstReturn k j)=(m,(Z.to_N (firstValue k j)-2)%N,None,None)) in Y.
 assert (V:(Z.to_N (firstValue k j)-2)%N=N.of_nat (firstToken k j-2))
    by (unfold firstToken;lia).
 rewrite V in Y.
 destruct R as (rs & G & a & b & t & E & _ & W & _).
 rewrite E in T,Y. rewrite visible_row in Y. change (t=[]) in T.
 injection Y as _ U X L. subst G a b t. rewrite E,W. reflexivity.
Qed.
