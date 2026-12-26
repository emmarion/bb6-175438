From L3 Require lin3e223_place lin3e227_upper lin3e229_hit lin3e255_tick lin3e257_measured lin3e271_full lin3e41_tow lin3e42_fast lin3e505_pay lin3e507_bill lin3e507_seq lin3e516_origin lin3e557_band.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e41_tow lin3e229_hit lin3e271_full lin3e42_fast.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e227_upper lin3e255_tick lin3e257_measured lin3e505_pay lin3e223_place.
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
Local Opaque lin3e530_ledger.inputAt.
From L3 Require Import lin3e516_origin.
Local Open Scope Z_scope.
Local Transparent lin3e530_ledger.inputAt lin3e257_exit.exitR.
Local Open Scope Z_scope.
Local Opaque lin3e39_inst.lam3 lin3e39_inst.kap3K.
From L3 Require Import lin3e507_seq lin3e507_bill lin3e557_band lin3e516_origin.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Lemma cost_floor f b c : LvD f -> 0<=b -> 0<=c ->
 (4100<=train_cost (dP f) b c)%N.
Proof.
 intros D B C. apply N2Z.inj_le. rewrite train_price by assumption.
 destruct D as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & A & _).
 set (P:=dP f) in *. fold (tollL P) in A.
 assert (L:0<=(128*4^Z.of_nat P+1)*b).
 { apply Z.mul_nonneg_nonneg;[pose proof (Z.pow_nonneg 4 (Z.of_nat P) ltac:(lia));lia|exact B]. }
 unfold hitCost. lia.
Qed.
Lemma long_hit ka d x :
 (6<=ka)%nat -> gateRange ka d ->
 hitValue (upperP ka) x (Z.of_N (fee ka d))=realHit ka d x.
Proof.
 intros K (_ & (B & _) & _ & (C & _) & _).
 change (hitValue (dP (lowD ka 3)) x
    (Z.of_N (train_cost (dP (lowD ka 3)) (exitPay ka (2*d+1) (S d)) (exitPay ka (2*d+2) (S d))))=realHit ka d x).
 rewrite (train_price (lowD ka 3) _ _ (root_ok ka (ka+5) (ka+6) 3 ltac:(lia)) B C).
 change (dP (lowD ka 3)) with (upperP ka).
 rewrite hit_closed by (exact (proj1 (regA_PL ka 1 ltac:(lia)))).
 replace (2*d+1)%nat with (S d+d)%nat by lia. replace (2*d+2)%nat with (S d+S d)%nat by lia.
 rewrite !rise_mark by exact K. reflexivity.
Qed.
