From L3 Require lin3e41_fin lin3e537_cross lin3ex6u_c_h20_adm lin3h17_limit lin3h18_twelve lin3h20_admt lin3x03_pay lin3x15_pay.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3h17_limit.
Import ListNotations.
From L3 Require Import lin3e41_fin lin3e537_cross.
Local Open Scope nat_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Opaque lin3e38_k2.kap2K lin3h15_e504_hist.due lin3e257_exit.exitR.
Local Open Scope Z_scope.
Local Notation matureLine := lin3x03_pay.anyLevel.
Theorem top_amount ka : (9<=ka<=ka)%nat -> loneAdmission (d3K ka 0 0 0) (@lin3h20_admt.firstAmount true ka).
Proof.
 intro K.
 assert (S2:(lin3x15_pay.anyDate ka 2)%nat) by (exact I).
 pose proof (lin3h17_limit.origin_small ka 24 ltac:(lia) ltac:(lia)) as H.
 pose proof (lin3h20_admt.origin_digit ka ltac:(lia)) as D.
 exact (@lin3ex6u_c_h20_adm.amount_adm true ka ltac:(lia) S2 H D).
Qed.
Theorem top_adm ka : (9<=ka<=ka)%nat -> lin3h18_twelve.topAdmit ka.
Proof.
 intro K. unfold lin3h18_twelve.topAdmit. rewrite lin3h20_admt.amount_call. exact (top_amount ka K).
Qed.
