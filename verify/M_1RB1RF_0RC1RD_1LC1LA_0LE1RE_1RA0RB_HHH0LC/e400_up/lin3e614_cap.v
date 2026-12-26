From L3 Require lin3e20_zone lin3e216_room lin3e38_lvl lin3e476_step lin3e565_seed lin3e584_plan lin3e597_height lin3e614_save lin3e93_sweep.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e476_step lin3e597_height lin3e584_plan.
Import ListNotations.
From L3 Require Import lin3e20_zone lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e223_place.bigToken lin3e224_rear.carryData lin3e281_clear.cleared lin3e41_tow.zoneT lin3e525_bridge.freeAt.
From L3 Require Import lin3e216_room lin3e38_lvl lin3e565_seed lin3e597_height.
Local Open Scope nat_scope.
Local Opaque p4 contactHeight altitude.
From L3 Require Import lin3e614_save.
Lemma credit_level k bare j v :
 contactHeight k+3<=reserve_at bare j ->
 (p4 (j+altitude k 1)<=Z.of_nat v)%Z ->
 wideCredit (PL k 4) v.
Proof.
 intros H G. unfold wideCredit.
 refine (Z.le_trans _ _ _ (compare_p4 _ _ _) G).
 change (4+PEof (Pnx (Pnx (thirdSize k)))<=j+altitude k 1).
 destruct (first_cost k) as [X Y]. unfold PEof,Pnx,reserve_at in *. destruct bare;lia.
Qed.
