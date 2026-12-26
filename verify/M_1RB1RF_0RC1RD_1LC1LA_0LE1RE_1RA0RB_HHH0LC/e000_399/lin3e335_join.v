From L3 Require lin3e111_item lin3e123_chk lin3e123_tg lin3e333_frozen lin3e334_five lin3e335_after lin3e51_sweepv.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e51_sweepv lin3e111_item lin3e123_tg lin3e123_chk lin3e333_frozen lin3e334_five lin3e335_after.
Local Open Scope Z_scope.
From Coq Require Import String.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope nat_scope.
Lemma frozen_class p g : p=N.to_nat 31395 ->
 gapb g 3 125588 125589=true ->
 inItB (XO (OB p g)) (toIt (JOc (OBb 31395 3 125588 125589))).
Proof. intros E G. split; [exact E|exact (gapb_ok _ _ _ _ G)]. Qed.
Local Opaque fgap lin3e330_generate.start_gap fast_after5.
Theorem actual_frozen : frozen_ok placed5.
Proof.
 apply frozen_class.
 - vm_compute. reflexivity.
 - rewrite <- gap5_eq. exact frozen_number.
Qed.
Local Opaque lin3e109_gh.rrOf lin3e206_single.single lin3e330_five.runs5 lin3e96_ind.nnL.
