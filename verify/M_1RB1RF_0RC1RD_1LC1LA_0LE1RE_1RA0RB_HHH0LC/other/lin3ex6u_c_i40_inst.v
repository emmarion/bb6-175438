From L3 Require lin3e221_loop lin3e302_pure lin3e304_many lin3e39_inst lin3e41_fin lin3e41_tow lin3e549_gate lin3e555_order lin3e570_ready lin3h17_e546_gate lin3h22_values lin3h30_ladder lin3h32_line lin3h36_four lin3i27_grow lin3i31_tower lin3x17_row.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e221_loop lin3e41_tow.
Import ListNotations.
From L3 Require Import lin3h30_ladder lin3e549_gate lin3e39_inst lin3e302_pure lin3h17_e546_gate lin3h22_values lin3e41_fin.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Notation mass := (@massAt true).
Local Notation lad := (@ladder true).
Local Notation am ka u := (@lin3h22_values.amountAt true ka u).
From L3 Require Import lin3e302_pure lin3h32_line.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K lam3 kap3K kapT lamT.
From L3 Require Import lin3h36_four.
Local Open Scope Z_scope.
Local Notation RL := (@lin3h17_e546_gate.rootLimit true).
From L3 Require Import lin3i27_grow lin3i31_tower.
Local Open Scope Z_scope.
Local Notation rowRect := lin3x17_row.rowRect.
Local Notation cfL := lin3h32_line.cfL.
Local Notation childClock := lin3e570_ready.childClock.
Local Notation priceTest := lin3e549_gate.priceTest.
Local Notation threshold := lin3e304_many.threshold.
Local Notation gainAt := lin3e555_order.gainAt.
Local Notation ka := (level 9).
Local Notation e2 := (d3K (level 9) 17 17 0).
Local Notation d2 := (d3K (level 9) 21 21 0).
Local Notation ds := (dscG (level 9)).
Local Notation h5 := (3*4486)%nat.
Local Notation m5 := (4*h5+17)%nat.
Local Notation m4 := (4*m5+102)%nat.
Local Notation m3 := (4*m4+1458)%nat.
Local Notation m2 := (4*m3+(4*4837+4003))%nat.
Local Notation U2 := (8+4*m3+1)%nat.
Local Notation K2 := (5+2*m3)%nat.
Local Notation U3 := (8+4*m4+2)%nat.
Local Notation K3 := (5+2*m4)%nat.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque lin3h22_values.amountAt.
Local Notation x3 := (childClock e2 (am ka 0)).
Local Notation W5 := (factor (dP (e4 ka 0)) (lamT 2)*(cfL (lamT 2) 4 1*W4 ka (lin3h30_ladder.coefAt 4 1))).
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Lemma rect_kc k a b c a' b' c' W (x:nat->Z) U K : rowRect (d3K k a b c) W x U K -> rowRect (d3K k a' b' c') W x U K.
Proof. intro R. exact R. Qed.
Lemma rect_low3 n a b c W U K :
 rowRect (e4 (level n) 0) W (childClock (d3K (level n) 17 17 0) (am (level n) 0)) U K ->
 rowRect (dscG (level n) 0) W
  (childClock (lin3i27_grow.lowD (d3K (level n) a b c) (dscG (level n)) 0) (lin3i27_grow.lowR n (d3K (level n) a b c) (dscG (level n)) 0)) U K.
Proof. intro R. cbn [lin3i27_grow.lowD lin3i27_grow.lowR]. exact R. Qed.
