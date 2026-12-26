From BusyCoq Require Individual62.
From L3 Require lin3b2_rle lin3e17_ret lin3e20_zone lin3e257_budget lin3e39_sz lin3e51_sweepv lin3e525_tick lin3e714_reserve lin3e715_saved lin3e722_place lin3e723_intro lin3e77_real lin3e93_sweep lin3f27_link.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b2_rle lin3e20_zone lin3e51_sweepv lin3e525_tick lin3e714_reserve lin3e715_saved lin3e93_sweep.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e653_start.horizonX lin3e554_source.initialUpper.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker lin3e653_start.horizonX lin3e554_source.initialUpper.
From L3 Require Import lin3e39_sz lin3e77_real lin3e17_ret lin3e257_budget lin3e722_place lin3e723_intro lin3f27_link lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque p4 lin3e111_marg.BQ.
Definition sH fr := match fr with F1=>0 | _=>1 end.
Definition frontS mg P fr q s := margin mg (p4 P) (fK fr) (sH fr) q 3 s.
Lemma frozen_view P g T :
 den (runsB P (Some g) T) 0inf=objsV [OB (2*P+3) g] (den T 0inf).
Proof.
 unfold runsB. rewrite sRuns_den. cbn [den].
 replace (PEof P) with (S (2*P+3)) by (unfold PEof;lia). rewrite WOv_fzB by lia. reflexivity.
Qed.
Definition pairOK P y g := priceA P y /\ priceB P g /\ ChSz P /\ residueB P g=3.
Definition botGuardS P fr (v:lin3e257_budget.fields) :=
 let '(_,G,a,b):=v in
 match a,b with
 | None,None => taggedGap (Pnx P) G
 | Some y,Some g => fr=FE /\ G=sixGap P /\ pairOK P y g
 | _,_ => False
 end.
