From L3 Require Import e101_to_i18_meter e112_to_e216_room e206_to_e618_low e25_to_e67_next e56_to_e84_odd.
From L3 Require lin3e456_mar.
From Coq Require Import Arith Lia ZArith.
From L3 Require lin3e35_kap lin3e221_loop lin3e742_level.
Import lin3e35_kap lin3e221_loop lin3e216_room lin3e740_test lin3e742_level.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque P0K.

(* Pay for the rear traversal in level coordinates. *)
Lemma paid_rear m u : 2*P0K (level m)+28<=u -> paidEnd m u.
Proof.
 intro L. refine (Z.le_trans _ _ _ (credit_limit m) _). apply compare_p4. lia.
Qed.
