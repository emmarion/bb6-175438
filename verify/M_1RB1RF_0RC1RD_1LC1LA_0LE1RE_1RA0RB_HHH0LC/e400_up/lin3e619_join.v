From L3 Require lin3e550_first lin3e615_room lin3e617_front lin3e617_path.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e93_sweep.p4 lin3e19_cert.debc lin3e27_law.U16' lin3e227_upper.tollL.
Local Open Scope nat_scope.
Local Opaque lin3e271_full.train_cost.
Local Open Scope nat_scope.
Local Opaque lin3e229_hit.hitY lin3e229_hit.hitValue lin3e230_cost.thirdGap.
From L3 Require Import lin3e617_path lin3e550_first.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e615_room lin3e617_front.
Local Open Scope nat_scope.
Lemma earlier_clock ds i j : i<=j -> clockAt ds i<=clockAt ds j.
Proof.
 intro A. replace j with (i+(j-i)) by lia. rewrite clock_ticks. lia.
Qed.
Lemma paid_prefix ds i j : i<=j -> due ds j -> due ds i.
Proof.
 intro A. induction ds as [|[d r] ds IH];[trivial|].
 intros [B V]. split;[|exact (IH V)]. intros x H.
 exact (B x (Nat.le_trans _ _ _ H (earlier_clock ds _ _ A))).
Qed.
Lemma active_horizon k ds :
 7<=k -> length ds=3 -> exists x,firstPrice k x /\ clockAt ds 3<=x.
Proof.
 intros K L. destruct (first_price k ltac:(lia)) as (x & X & _).
 exists x. split;[exact X|]. rewrite (proj1 (third_clock ds L 3)).
 pose proof (growth_room k x K X). lia.
Qed.
