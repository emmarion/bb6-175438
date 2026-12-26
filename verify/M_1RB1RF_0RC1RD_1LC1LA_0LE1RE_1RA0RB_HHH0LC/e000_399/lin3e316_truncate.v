From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_tow lin3e34_tr lin3e20_zone.
Import ListNotations.
From L3 Require Import lin3e223_place lin3e255_base lin3e221_loop.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Lemma truncate_data ds ss e st es ts :
 length ss=length ds ->
 TowD (ds++e::es) -> TInv (ds++e::es) (ss++st::ts) ->
 TowD ds /\ TInv ds ss /\ LvD e /\ InvLd e st.
Proof.
 revert ss. induction ds as [|d ds IH];intros [|s ss] H L I0;try discriminate.
 - exact (conj I (conj I (conj (proj1 L) (proj1 I0)))).
 - injection H as H.
   destruct (IH ss H (proj2 (proj2 L)) (proj2 (proj2 I0))) as (U & V & X).
   split;[|split;[|exact X]].
   + split;[exact (proj1 L)|]. split;[destruct ds;[exact I|exact (proj1 (proj2 L))]|exact U].
   + split;[exact (proj1 I0)|]. split;[|exact V].
     destruct ds,ss;try discriminate;[exact I|exact (proj1 (proj2 I0))].
Qed.
Lemma split_runs d ds s ss e es st ts Rt :
 let lower:=d::ds in let low:=s::ss in
 length ss=length ds -> TowD (lower++e::es) ->
 runsZ (dP d) (zoneT (lower++e::es) (low++st::ts) []) Rt =
 runsZ (dP d) (zoneT lower low [])
   (runsZ (dP e) (zoneT (e::es) (st::ts) []) Rt).
Proof.
 revert d s ss. induction ds as [|f ds IH];intros d s ss lower low H L;
   unfold lower,low;cbn [app zoneT];destruct (lvOf (dP d) s) as [[g a] b];cbn [runsZ].
 - destruct ss;[|discriminate]. cbn [app zoneT]. rewrite (proj1 (proj1 (proj2 L))). reflexivity.
 - destruct ss as [|u ss];[discriminate|]. injection H as H. cbn [app].
   rewrite <- (proj1 (proj1 (proj2 L))).
   exact (f_equal (fun x=>trailRuns g (runsA (dP d) a (runsB (dP d) b x)))
      (IH f u ss H (proj2 (proj2 L)))).
Qed.
Lemma truncate_tower n N k i t l Rt d ds s ss e es st ts c :
 let lower:=d::ds in let low:=s::ss in
 dP d=upperP (level n) -> length ss=length ds -> TowD (lower++e::es) ->
 TowerAt n N k i t l Rt (lower++e::es) (low++st::ts) c ->
 TowerAt n N k i t l (runsZ (dP e) (zoneT (e::es) (st::ts) []) Rt) lower low c.
Proof.
 intros lower low Size Len L [T [A R]].
 split;[exact (proj1 (proj2 (truncate_data lower low e st es ts (f_equal S Len) L T)))|].
 split;[exact A|]. unfold denZ in R |- *. rewrite <-Size in R |- *.
 unfold lower,low. rewrite <- (split_runs d ds s ss e es st ts Rt Len L). exact R.
Qed.
