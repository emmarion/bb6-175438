From L3 Require Import e110_to_h08_path e17_to_f74_low e184_to_e227_upper e20_to_ex5_tie e232_to_e493_land e246_to_h10_exit e259_to_i38_budget
 e272_to_h69_last e343_to_e695_law e395_to_e761_measure e450_to_xi2_site e477_to_f03_head e491_to_e706_join e499_to_e512_hit e648_to_x93_return
 e650_to_xv4_visit e674_to_i47_put e678_to_e716_rear e734_to_x03_tape e756_to_i22_rear e774_to_xf2_cut e786_to_v10_fold e83_to_e89_tokj
 ex1_to_ya1_cond ex6u_to_xb1_scan ex6u_to_xt1_lroot ex6u_to_xt1_lscan ex6u_to_xw8_marg ex6u_to_xy2_mid exv_to_exv_rows f17_to_h93_rows f29_to_v23_size
 i12_to_w12_guards i42_to_xy3_slot v20_to_xm9_room x07_to_x29_debris x28_to_ya7_exit.
From BusyCoq Require BB62 TM.
From L3 Require lin3h94_tail lin3x21_open.
From L3 Require lin3e41_tow lin3e221_loop.
Import lin3e573_order lin3e257_measured lin3e259_index lin3e41_tow lin3e221_loop.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require lin3r_rules lin3e9_unit.
Import lin3r_rules lin3e9_unit lin3e20_zone.
From Coq Require Import List Arith Lia NArith ZArith Bool.
From L3 Require lin3e35_kap lin3y01h_cap.
Import lin3e223_place lin3e83_law lin3e35_kap lin3y01h_cap lin3ex6u_y01h_free.
Import ListNotations.
Local Open Scope bool_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e659_bound.wideMarker valueAt lin3e678_scale.dropScale lin3e227_upper.tollL lin3e671_law.rootDate lin3e669_align.rootLen
 lin3e594_prefix.passGaps lin3e696_room.lastRoom lin3e716_iter.rearAfter lin3e716_seed.rootSeed upperP lin3e699_guard.lastTurn lin3e787_visit.lastRear
 lin3e712_rest.previousGaps lin3e786_switch.secondToll lin3f01_enter.trainRuns lin3f01_enter.olderRuns lin3f01_enter.trailIndex lin3f01_trail.tailAt
 lin3f01_trail.headFits.
Local Notation "a &&& b" := (if a then b else false) (at level 40, left associativity, only parsing) : bool_scope.
Local Open Scope nat_scope.
Inductive stopKind := CrossOne | CrossTwo | CrossFour | MergeShort | MergeFull | MergeLift | CrossThree | OtherPass.
Definition idx (d:Z) : Z := ((d-9)/4)%Z.
Definition quo (d:Z) : Z := ((d-9) mod 4)%Z.
Definition hzOf (D:list Z) (j:nat) : Z := idx (List.nth j D 9%Z).
Definition qzOf (D:list Z) (j:nat) : Z := quo (List.nth j D 9%Z).
Definition tz (D:list Z) (j:nat) : Z := (9+4*hzOf D j+qzOf D j)%Z.
