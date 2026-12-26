From BusyCoq Require TM.
From L3 Require lin3e20_zone lin3e223_place lin3e227_upper lin3e41_tow lin3e437_six lin3e554_source lin3e573_order lin3e594_prefix lin3e653_start lin3e659_bound lin3e695_drop lin3e695_line lin3e714_train lin3e716_iter lin3e716_rear lin3e725_tag lin3e727_lean lin3e727_object lin3e727_paid lin3r_rules.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e20_zone lin3e41_tow lin3e223_place lin3e227_upper lin3e573_order lin3e659_bound lin3e714_train lin3e716_rear.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e671_law.rootDate valueAt wideMarker.
From L3 Require Import lin3e594_prefix lin3e716_iter lin3e695_drop lin3e437_six lin3e554_source lin3e653_start lin3e695_line lin3e725_tag lin3e727_object.
Local Open Scope nat_scope.
Local Opaque horizonX initialUpper.
From L3 Require Import lin3e727_paid lin3e727_lean.
Local Open Scope nat_scope.
Theorem second_strip_turn n f k u m B q c :
 let d:=secondD k in let r:=initialUpper k in let h:=wideMarker d r u in let P:=(Pnx (upperP k)) in
 7<=k -> horizonX k<=u -> 0<h -> h+2<=m ->
 canKeep d r u m -> pricesFit d r u m ->
 64<=q -> q+P+4+(m-h)<=limit P ->
 scanning n 10 f P q (putRear d r u m B) c ->
 exists dst,c -[tm]->* dst /\ scanning n 10 false P (q+P+3+(m-h)) B dst.
Proof.
 intros d r h P K U H J (_ & _ & F & X & _) G Q V A.
 unfold putRear in A. fold h P in A.
 destruct (Z.leb (tollL (dP d)) (valueAt d r u h)) eqn:Cost.
 - apply Z.leb_le in Cost.
   exact (second_strip_paid n f k u m B q c K U H ltac:(fold d r h;lia) G Q V Cost A).
 - apply Z.leb_gt in Cost.
   set (gs:=skipn (S h) (passGaps d r u m)).
   destruct (second_remaining k u m (S h) G) as [Len T]. fold d r gs in Len,T.
   pose proof (proj2 (aligned_drop d _ (second_lined k K) X (conj F Cost))) as D.
   destruct (second_strip_lean n f k u B q c (fall d (valueAt d r u h)) gs K U ltac:(lia) T Q
     ltac:(fold h P;lia) (conj F Cost) D A) as (dst & Run & R).
   exists dst. replace (q+P+3+(m-h)) with (q+P+4+length gs) by lia. exact (conj Run R).
Qed.
