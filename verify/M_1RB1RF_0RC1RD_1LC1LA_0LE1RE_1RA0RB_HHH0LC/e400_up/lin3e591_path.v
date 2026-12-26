From L3 Require lin3e589_count lin3e591_tests.
From Coq Require Import ZArith Lia Arith List.
From L3 Require Import lin3e589_count.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e39_inst.lamT lin3e39_inst.kapT lin3e39_inst.cT lin3e38_lvl.PL lin3e9_inv.mZ lin3e35_kap.P0K.
From L3 Require Import lin3e591_tests.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Definition certPath k h :=
 forall z,0<requests h z -> localCert k z (requests h z).
