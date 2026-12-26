From L3 Require lin3e267_class lin3e270_complete lin3e270_range lin3e39_ncfz lin3e40_x lin3e41_tow lin3e581_range lin3h41_class.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e41_tow.
Import ListNotations.
From L3 Require Import lin3e39_ncfz.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Opaque lin3e38_k2.kap2K lin3e39_inst.lam3 lin3e39_inst.kap3K lin3e39_inst.kapT lin3e39_inst.lamT.
From L3 Require Import lin3e581_range lin3e267_class lin3e270_range lin3h41_class.
Local Open Scope Z_scope.
Local Notation descriptor := lin3e267_class.descriptor.
Local Notation span := lin3e270_range.span.
Definition towerD ka i a b w := descriptor ka i ucb3 (span ka i) a b w.
Lemma tower_ok ka i a b w : (6<=ka)%nat -> (3<=i<=100)%nat -> LvD (towerD ka i a b w).
Proof.
 intros K I. destruct (upper_widths ka i K ltac:(lia)) as (W1 & W2). unfold childH in W1,W2.
 apply lin3e267_class.valid_descriptor;[lia|lia|lia|exact (lin3e40_x.clsX_D _ (or_introl eq_refl))|].
 exact (lin3e270_complete.higher_windows ka i ltac:(lia) ltac:(lia)).
Qed.
