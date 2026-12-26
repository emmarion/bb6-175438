From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_tow.
Import ListNotations.
From L3 Require Import lin3e263_age lin3e263_rule lin3e263_period lin3e264_height.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition extraCount b Q := height (Q-16*b)-2.
Definition layout (d f:ldat) (profile:nat->ldat) b Q :=
 d::f::map profile (seq 0 (extraCount b Q)).
Lemma layout_length d f profile b Q :
 length (layout d f profile b Q)=height (Q-16*b).
Proof.
 unfold layout,extraCount. cbn [length]. rewrite length_map,length_seq.
 pose proof (proj1 (height_band (Q-16*b))). lia.
Qed.
Lemma layout_next d f profile A b Q :
 let ds:=layout d f profile b Q in let e:=profile (extraCount b Q) in
 16*b<=Q ->
 ds++extra ds e (established A 1 b) Q=layout d f profile b (Q+1).
Proof.
 intros ds e H. set (x:=Q-16*b) in *.
 pose proof (growth_period d f (map profile (seq 0 (extraCount b Q))) e A b Q H) as E.
 change (extra (layout d f profile b Q) e (established A 1 b) Q=[e] <->
    Nat.divide (4^length (layout d f profile b Q)) (x+1)) in E.
 rewrite layout_length in E. fold x ds in E. rewrite height_div in E.
 assert (R:Q+1-16*b=x+1) by (unfold x;lia).
 change (ds++extra ds e (established A 1 b) Q=d::f::map profile (seq 0 (height (Q+1-16*b)-2))).
 rewrite R,height_tick. destruct (Nat.eqb_spec (x+1) (4^height x)) as [Same|n].
 - rewrite (proj2 E Same).
   replace (S (height x)-2) with (extraCount b Q+1)
      by (unfold extraCount;fold x;pose proof (proj1 (height_band x));lia).
   rewrite seq_app,map_app,Nat.add_0_l. reflexivity.
 - destruct (extra_cases ds e (established A 1 b) Q) as [T|T].
   + rewrite T,app_nil_r. reflexivity.
   + contradiction (n (proj1 E T)).
Qed.
