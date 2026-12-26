From BusyCoq Require TM.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e41_tow lin3e223_place lin3e227_upper lin3e257_measured lin3e504_hist lin3e573_order lin3e659_bound lin3e671_law lin3e714_train lin3e715_saved lin3e716_rear.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque rootDate valueAt wideMarker.
From L3 Require Import lin3e718_object lin3e594_prefix lin3e716_iter lin3e695_drop lin3e695_base lin3e718_paid lin3e718_lean.
Local Open Scope nat_scope.
Theorem strip_turn n k u m B q c :
 let d:=lowD k 3 in let r:=due k 0 in let h:=wideMarker d r u in let P:=upperP k in
 7<=k -> rootDate k<=u -> 0<h -> h+2<=m ->
 canKeep d r u m -> validMarks k u m ->
 64<=q -> q+P+4+(m-h)<=limit P ->
 reading n P q (putRear d r u m B) c ->
 exists dst,c -[tm]->* dst /\ reading n P (q+P+3+(m-h)) B dst.
Proof.
 intros d r h P K U H J (_ & _ & F & X & _) G Q V A.
 unfold putRear in A. fold h P in A.
 destruct (Z.leb (tollL (dP d)) (valueAt d r u h)) eqn:Cost.
 - apply Z.leb_le in Cost.
   exact (strip_paid n k u m B q c K U H ltac:(fold d r h;lia) G Q V Cost A).
 - apply Z.leb_gt in Cost.
   set (gs:=skipn (S h) (passGaps d r u m)).
   destruct (remaining_marks k u m (S h) G) as [Len T]. fold d r gs in Len,T.
   pose proof (proj2 (aligned_drop d _ (root_lined k K) X (conj F Cost))) as D.
   destruct (strip_lean n k u B q c (fall d (valueAt d r u h)) gs K U ltac:(lia) T Q
     ltac:(fold h P;lia) (conj F Cost) D A) as (dst & Run & R).
   exists dst. replace (q+P+3+(m-h)) with (q+P+4+length gs) by lia. exact (conj Run R).
Qed.
Lemma previous_valid k u :
 let d:=lowD k 3 in let r:=due k 0 in
 7<=k -> validMarks k (S u) (wideMarker d r u).
Proof. intros d r K. exact (saved_gaps k u K). Qed.
