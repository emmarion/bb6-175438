From L3 Require lin3e223_place lin3e229_hit lin3e255_tick lin3e257_measured lin3e271_full lin3e41_tow lin3e42_fast lin3h15_base lin3h15_e505_pay lin3h16_e507_bill lin3h16_e507_seq lin3h17_e516_origin lin3h17_e557_band.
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
From L3 Require Import lin3e255_tick lin3e257_measured lin3e223_place.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e525_tick.lastPaid lin3e257_div.token lin3e505_pay.exitPay lin3e257_gate.outR.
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
Local Open Scope Z_scope.
Local Transparent lin3e530_ledger.inputAt lin3e257_exit.exitR.
Local Open Scope Z_scope.
Local Opaque lin3e39_inst.lam3 lin3e39_inst.kap3K.
From L3 Require Import lin3h15_base lin3h15_e505_pay lin3h16_e507_bill lin3h16_e507_seq lin3h17_e557_band lin3h17_e516_origin.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque exitPay.
Section Line.
Context {LINE_ : Line}.
Local Notation rise_mark := (@lin3h17_e516_origin.rise_mark LINE_).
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
End Line.
