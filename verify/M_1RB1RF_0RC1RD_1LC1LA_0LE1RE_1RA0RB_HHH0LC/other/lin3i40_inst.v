From L3 Require lin3e221_loop lin3e41_fin lin3e570_ready lin3h22_values lin3h36_four lin3h42_rect lin3i27_grow lin3i31_tower.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e221_loop.
Import ListNotations.
From L3 Require Import lin3h22_values lin3e41_fin.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Notation am ka u := (@lin3h22_values.amountAt true ka u).
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K lin3e39_inst.lam3 lin3e39_inst.kap3K lin3e39_inst.kapT lin3e39_inst.lamT.
From L3 Require Import lin3h36_four lin3h42_rect lin3i27_grow lin3i31_tower.
Local Open Scope Z_scope.
Local Notation rowRect := lin3h42_rect.rowRect.
Local Notation childClock := lin3e570_ready.childClock.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque lin3h22_values.amountAt.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Lemma rect_kc k a b c a' b' c' W (x:nat->Z) U K : rowRect (d3K k a b c) W x U K -> rowRect (d3K k a' b' c') W x U K.
Proof. intro R. exact R. Qed.
Lemma rect_low3 n a b c W U K :
 rowRect (e4 (level n) 0) W (childClock (d3K (level n) 17 17 0) (am (level n) 0)) U K ->
 rowRect (dscG (level n) 0) W
  (childClock (lin3i27_grow.lowD (d3K (level n) a b c) (dscG (level n)) 0) (lin3i27_grow.lowR n (d3K (level n) a b c) (dscG (level n)) 0)) U K.
Proof. intro R. cbn [lin3i27_grow.lowD lin3i27_grow.lowR]. exact R. Qed.
