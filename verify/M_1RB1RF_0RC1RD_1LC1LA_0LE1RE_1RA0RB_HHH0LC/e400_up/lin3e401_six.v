From L3 Require lin3e394_scale lin3e401_scale.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e394_scale lin3e401_scale.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition remSix := N.to_nat 16411559-2.
Lemma six_train : N.to_nat 16411559=S (S remSix) /\ far_scale (acrossSize 2) remSix.
Proof.
 unfold remSix,far_scale. pose proof (proj2 six_sizes). lia.
Qed.
Lemma end_size_six : Z.of_nat (remSix+S (acrossSize 2))=48472322%Z.
Proof.
 pose proof (proj2 six_sizes). unfold remSix. lia.
Qed.
Local Opaque lin3e203_ret.power lin3e93_sweep.p4 remSix.
