From L3 Require lin3e20_zone lin3e223_place lin3e257_measured lin3e259_index lin3e323_base lin3e34_tr lin3e41_tow lin3e437_six lin3e504_hist lin3e505_clock lin3e554_source lin3e558_quiet lin3e594_prefix lin3e659_bound lin3e664_solid lin3e668_law lin3e716_rear.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e20_zone lin3e34_tr lin3e41_tow lin3e323_base lin3e594_prefix lin3e659_bound lin3e664_solid.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque wideMarker lin3e573_order.valueAt lin3e678_scale.dropScale lin3e227_upper.tollL.
From L3 Require Import lin3e716_rear lin3e223_place lin3e257_measured lin3e259_index lin3e437_six lin3e504_hist lin3e505_clock lin3e554_source lin3e558_quiet lin3e668_law.
Local Open Scope nat_scope.
Definition secondRear k C T :=
 let d:=secondD k in let r:=initialUpper k in let v:=finalCall C in
 intact d r (S v) (wideMarker d r v) /\
 exists B,T=trailRuns (passGaps d r (S v) (wideMarker d r v)) B.
Definition rootFields k C G a b T :=
 let d:=lowD k 3 in let r:=lin3e504_hist.due k 0 in let m:=markerAt 2 C in
 let rs:=saved d r C m in
 ordinary C (length rs,G,a,b) /\
 stocked (dP d) (dM d) [lvOf (dP d) (rs,G,a,b)] /\ secondRear k C T.
Definition originalRear k G a b T :=
 let P:=upperP k in trailRuns [G] (runsA P a (runsB P b T)).
Lemma root_kept d r C m G a b T :
 intact d r C m ->
 kept d r C m T [lvOf (dP d) (saved d r C m,G,a,b)]
  (trailRuns [G] (runsA (dP d) a (runsB (dP d) b T))).
Proof. intro I. split;[exact I|]. cbn [lvOf runsZ]. rewrite split_trail. reflexivity. Qed.
