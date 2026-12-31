(* 1 former file, as a module of its old name. *)
From Coq Require Import Arith List NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import e101_to_i18_meter e25_to_e67_next.
From L3 Require lin3e742_level.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope Z_scope.

Module lin3i18_cap.
Import lin3e35_kap lin3e56_memo lin3e221_loop lin3e742_level lin3e93_sweep.
Local Opaque lp P0K.
(* The bound on the cells passed, at any height e above a row. *)
Theorem meter_limit m e : (13*P0K (level m)+17<=e)%nat -> (lin3i18_meter.startCap m<=p4 (e-7))%Z.
Proof.
 intro E. rewrite p4_eq. apply Z.pow_le_mono_r;[lia|].
 pose proof (level_price m). lia.
Qed.
End lin3i18_cap.
