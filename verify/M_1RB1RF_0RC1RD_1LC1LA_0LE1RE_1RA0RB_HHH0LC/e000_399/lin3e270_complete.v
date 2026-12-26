From L3 Require lin3e137_cnt lin3e257_measured lin3e259_block lin3e264_layout lin3e267_class lin3e268_horizon lin3e268_profile lin3e268_sizes lin3e270_land lin3e270_merge lin3e270_range lin3e39_ncfz lin3e41_fin lin3e41_tow.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_tow lin3e41_fin.
Import ListNotations.
From L3 Require Import lin3e259_block lin3e264_layout lin3e267_class lin3e39_ncfz lin3e257_measured lin3e268_profile lin3e137_cnt lin3e268_sizes lin3e268_horizon lin3e270_range lin3e270_land lin3e270_merge.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e38_lvl.PL windows.
Theorem higher_windows ka i :
 3<=ka -> 3<=i -> windows ka i ucb3 (span ka i).
Proof.
 intros K I0. exact (conj (higher_landing ka i K I0) (higher_merge ka i K I0)).
Qed.
Theorem windows_all_levels m : beyond_five m.
Proof.
 intros z [L U]. replace (width (m+3) z) with (span (m+3) (S z))
   by (unfold width,span;lia).
 apply higher_windows;lia.
Qed.
Theorem level_profile m irr Q A b a j w v x u y :
 let ka:=m+3 in
 2*pairsAt A Q<=cntA m irr ->
 TowD (layout (lowD ka v) (d3K ka x u y) (higher ka a j w) b Q).
Proof.
 intros ka L. apply all_sizes;[unfold ka;lia|].
 exact (frame_covered m irr A b Q L (windows_all_levels m)).
Qed.
Local Opaque lin3e221_start.count5 cntA extraCount.
