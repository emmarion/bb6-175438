From L3 Require lin3e257_gate lin3e273_local lin3e273_merge.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Nia Cache.
Unset Lia Cache.
Lemma lands_landing d x g : lin3e257_gate.lands d x g -> lin3e273_local.landing d x g.
Proof.
 intros (H1 & H2 & H3). split;[exact H1|]. split;[exact H2|].
 unfold lin3e273_merge.gate. rewrite H3. reflexivity.
Qed.
Local Opaque lin3e38_k2.kap2K lin3e257_exit.exitR lin3e39_inst.lam3 lin3e39_inst.kap3K lin3e229_hit.hitValue lin3e257_div.token lin3e257_div.bill lin3e230_cost.thirdGap lin3e227_upper.tollL.
