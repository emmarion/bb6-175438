From L3 Require lin3e197_dash lin3e201_apply lin3e20_zone lin3e219_path lin3e221_loop lin3e223_place lin3e224_cross lin3e225_path lin3e226_space lin3e226_train lin3e230_fire lin3e35_kap lin3e41_fin lin3e512_turn lin3e520_gaps lin3e537_cross lin3h15_e505_step lin3h17_e512_turn lin3h18_touch.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e35_kap.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e221_loop lin3e223_place lin3e230_fire lin3e512_turn lin3h15_e505_step lin3h17_e512_turn lin3e20_zone.
Import ListNotations.
From L3 Require Import lin3e537_cross lin3e520_gaps lin3e41_fin lin3e224_cross lin3e225_path lin3e226_space lin3e226_train lin3e219_path lin3e201_apply lin3h18_touch.
Local Open Scope nat_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Opaque lin3e227_relay.balanceAt.
Lemma sizes_gap n : exitSize n+4<=third (level n).
Proof.
 destruct (lin3e201_apply.sizes n) as (T & E & _). pose proof (lin3e219_path.depth_formula n) as D.
 unfold third,exitSize,trainExit,qHigh,childP,upperP,Pnx,PK,level,lin3e197_dash.wide in *. lia.
Qed.
Definition topAdmit ka := loneAdmission (d3K ka 0 0 0) (callAmount ka 4 (@refund true ka 2)).
Definition twelveZone ka (v:nat) : list lev :=
 @lin3h15_e505_step.line true ka 12 (startRow 6 (@refund true ka 4)) (fresh v).
