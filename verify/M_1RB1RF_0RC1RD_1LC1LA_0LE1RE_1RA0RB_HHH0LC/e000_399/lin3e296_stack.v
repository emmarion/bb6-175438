From L3 Require lin3e221_loop lin3e236_fresh lin3e254_affine lin3e254_loop lin3e255_tick lin3e257_budget lin3e257_measured lin3e259_block lin3e259_index lin3e262_seed lin3e263_age lin3e263_live lin3e263_scheme lin3e264_layout lin3e264_step lin3e268_profile lin3e287_level lin3e291_tower lin3e295_lift lin3e296_summit lin3e38_k2 lin3e38_up lin3e41_fin lin3e41_tow.
From L3 Require Import lin3e259_block lin3e264_layout lin3e264_step lin3e259_index lin3e255_tick lin3e262_seed lin3e257_measured lin3e263_live lin3e287_level lin3e295_lift.
From Coq Require List. Import Coq.Lists.List.ListNotations.
From L3 Require Import lin3e254_affine lin3e254_loop.
Local Open Scope Z_scope.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e38_k2.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e38_up lin3e236_fresh lin3e221_loop lin3e41_tow lin3e41_fin lin3e268_profile lin3e257_budget lin3e263_age lin3e263_scheme lin3e291_tower lin3e296_summit.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e227_relay.balanceAt lin3e137_cnt.cntA summit shift4 TInv lin3e254_series.series4.
Theorem ready_stack n N l Rt r h u rs y v H b st c w w' a j e A Q skip :
 let ka:=level n in let Q1:=Q/4 in
 let D:=table_at ka w (ka+7) (ka+8) w' a j e in
 let p:=higher ka a j e in
 u<=h -> b<=H -> extraCount skip Q=1 -> clockAt Q=0 -> clockAt Q1=0 ->
 length rs=markerAt (A/4) Q1 -> length (rsOf st)=1 ->
 dated created (Q1/4-skip) (brief st) ->
 Stack4 n N (pairsAt A Q) (indexAt A Q) (waitingAt A Q) (markerAt A Q)
    l Rt r h u rs y v H b st c ->
 compactInv n N l Rt (lowD ka w) (lin3e262_seed.middle ka w') p A skip Q (brief st) c /\
 summit 2 D (established A 1 skip) Q (currentR ka A Q) 15=shift4 ka b v.
Proof.
 intros ka Q1 D p E J Ext C F M Len T P.
 pose proof (proj2 (proj1 (proj2 P))) as Top.
 destruct (from_stack4 n N _ _ _ _ l Rt r h u rs y v H b st c w w' a j e E J P)
   as (xs & g & X & W).
 assert (K:3<=ka) by (unfold ka,level;lia).
 assert (L:TowD (rows4 ka w w' a j e)).
 { split;[exact (root_ok ka _ _ _ K)|]. split;[exact (ch23_K ka _ _ _ _ _ _ K)|exact (tow34_K ka _ _ _ _ _ _ K)]. }
 assert (U:upperTime (established A 1 skip) Q=Q1) by (unfold upperTime,Q1;cbn [omitted];lia).
 split.
 - unfold compactInv,layout. rewrite Ext.
   change (LiveInv n N l Rt (lowD ka w::lin3e262_seed.middle ka w'::p 0::[]) A 1 skip Q (brief st) c).
   unfold p. cbn [higher].
   refine (enter_live n N l Rt (ka+5) (ka+6) w [lin3e262_seed.middle ka w';d4K ka a j e]
    [freshL xs g;freshL rs y;st] A 1 skip Q (brief st) c L _ W).
   cbn [timed]. rewrite U.
   exact (conj (conj I (conj (eq_sym C) X))
          (conj (conj I (conj (eq_sym F) M)) (conj T (conj eq_refl eq_refl)))).
 - refine (three_counter (lowD ka w) (lin3e262_seed.middle ka w') (d4K ka a j e)
    (freshL xs g) (freshL rs y) st (currentR ka A Q) (shift4 ka b v) (established A 1 skip) Q D eq_refl eq_refl eq_refl
    L (hres2_K ka K) (proj1 W) (proj2 (proj1 (proj2 W))) Top Len eq_refl eq_refl X _).
   rewrite U. exact M.
Qed.
