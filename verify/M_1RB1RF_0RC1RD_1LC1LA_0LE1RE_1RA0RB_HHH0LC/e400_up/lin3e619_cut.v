From L3 Require lin3e20_zone lin3e213_train lin3e619_balance lin3e619_guard lin3e93_sweep.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e20_zone lin3e213_train lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque p4 lin3e19_cert.debc lin3e27_law.U16' lin3e227_upper.tollL.
From L3 Require Import lin3e619_balance.
Local Open Scope nat_scope.
Local Opaque savedWord lin3e271_full.train_cost mergeFee.
From L3 Require Import lin3e619_guard.
Local Open Scope nat_scope.
Local Opaque lin3e229_hit.hitY lin3e229_hit.hitValue lin3e230_cost.thirdGap.
Local Open Scope Z_scope.
Definition shortEnd P x := mergeFee P x+2*p4 (Pnx P).
Lemma short_exact P x u : shortInterval P x u <-> mergeFee P x<=u<shortEnd P x.
Proof. unfold shortInterval,shortEnd. rewrite fourS. lia. Qed.
