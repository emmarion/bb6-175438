From L3 Require lin3e34_tr lin3e38_lvl lin3e41_fin lin3e41_tow lin3e42_fast lin3e437_six lin3e550_first lin3e554_source lin3e565_seed lin3e565_tail lin3e570_block lin3e570_row lin3e572_depth lin3e572_real lin3e572_step lin3e597_cut lin3e597_fund lin3e767_fund lin3e772_rich lin3e774_inside.
From Coq Require Import List Arith Lia NArith ZArith.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_tow lin3e42_fast lin3e550_first lin3e570_row lin3e572_step lin3e34_tr lin3e38_lvl lin3e565_seed lin3e570_block lin3e437_six lin3e597_fund lin3e597_cut lin3e565_tail lin3e41_fin lin3e572_real lin3e554_source lin3e572_depth.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e584_row.profile lin3e584_plan.amount lin3e634_seed.next_input lin3e695_turn.firstTest lin3e637_depth.finalPrice lin3e637_depth.deepState.
From L3 Require Import lin3e767_fund lin3e774_inside lin3e772_rich.
Local Open Scope nat_scope.
Lemma train_room k x y :
 let d:=desc (thirdData k 0) in let r:=base (thirdData k 0) in
 7<=k -> firstPrice k x -> thirdLimit k x y ->
 y=S (thirdDate (thirdLength y)) -> trainPrice d (rowPrice d r y) ->
 (MRof (dP d) (rowPrice d r y)<=Z.of_N (slotFee d r y)-4)%Z.
Proof.
 intros d r K X Y H Band.
 refine (full_paid _ _ _ _ (regA_PL k 3 ltac:(lia)) (phase_rich k x y K X Y) _ (proj2 (train_limits d _ (regPL k 3 ltac:(lia)) Band))).
 refine (proj1 (price_bounds d r (thirdDate (thirdLength y)) _)).
 change (rowFund (d4K k 0 0 0) (nextBase (secondD k) (initialUpper k)) (thirdDate (thirdLength y))).
 rewrite (start_regular k x ltac:(lia) X).
 pose proof (proj1 (proj2 Y)).
 exact (proj2 (fund_regular k x y (thirdDate (thirdLength y)) ltac:(lia) X Y ltac:(lia)) ltac:(lia)).
Qed.
