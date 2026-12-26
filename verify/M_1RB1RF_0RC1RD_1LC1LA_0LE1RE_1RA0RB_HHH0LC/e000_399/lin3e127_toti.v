From BusyCoq Require Import ES_v3.
From Coq Require Import Znumtheory Zpow_facts.
From BusyCoq Require Import Individual62.
From L3 Require Import lin3b1_jump lin3e9_unit lin3e9_inv lin3e35_kap lin3e38_sz.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma AP_R n : RegSz n -> AP n = 6 * Z.of_N (LpN n) - 3 * Z.of_nat n - 10.
Proof. intros (Hn & E & _). rewrite (AP_closed n ltac:(lia)), kap_kapG, E. lia. Qed.
