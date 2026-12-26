From L3 Require lin3e41_tow lin3e570_row lin3h22_values lin3h52_chain lin3h52_tower lin3x17_row lin3x34_c_h50_bridge.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e41_tow.
Import ListNotations.
From L3 Require Import lin3h22_values.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K lin3e39_inst.lam3 lin3e39_inst.kap3K lin3e39_inst.kapT lin3e39_inst.lamT.
From L3 Require Import lin3e570_row.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Local Notation rowRect := lin3x17_row.rowRect.
Local Notation amK ka := (@lin3h22_values.amountAt true ka 0).
Local Open Scope nat_scope.
Local Notation amF ka := (fun u:nat=>@lin3h22_values.amountAt true ka u).
Lemma two_amount ka (d2:ldat) W U K u : rowRect d2 W (amF ka) U K -> u<=U ->
 rowIn d2 (amK ka) u=@lin3h52_chain.amtD true ka (2*S u+2).
Proof.
 intros R H. rewrite lin3h52_tower.amt_call. symmetry.
 exact (lin3x34_c_h50_bridge.rect_input _ _ _ _ _ R u H).
Qed.
