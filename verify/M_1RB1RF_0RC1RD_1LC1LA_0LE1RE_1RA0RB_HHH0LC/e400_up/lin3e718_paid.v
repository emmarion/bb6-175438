From BusyCoq Require TM.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e38_lvl lin3e223_place lin3e227_upper lin3e257_measured lin3e504_hist lin3e525_tick lin3e573_order lin3e659_bound lin3e671_law lin3e714_train lin3e715_saved lin3e716_rear lin3e717_paid.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque rootDate valueAt wideMarker.
From L3 Require Import lin3e718_six lin3e718_object lin3e594_prefix.
Local Open Scope nat_scope.
Definition validMarks k u m :=
 let gs:=passGaps (lowD k 3) (due k 0) u m in
 length gs=m /\ Forall (taggedGap (upperP k)) gs.
Lemma remaining_marks k u m j :
 let gs:=skipn j (passGaps (lowD k 3) (due k 0) u m) in
 validMarks k u m -> length gs=m-j /\ Forall (taggedGap (upperP k)) gs.
Proof.
 intros gs [L G]. split;[unfold gs;now rewrite length_skipn,L|].
 rewrite <-(firstn_skipn j _) in G. apply Forall_app in G. exact (proj2 G).
Qed.
Lemma strip_paid n k u m B q c :
 let d:=lowD k 3 in let r:=due k 0 in let h:=wideMarker d r u in let P:=upperP k in
 7<=k -> rootDate k<=u -> 0<h -> h<m -> validMarks k u m ->
 64<=q -> q+P+4+(m-h)<=limit P ->
 (tollL P<=valueAt d r u h)%Z ->
 reading n P q (paidRear d r u h (remainderAt d r u m h B)) c ->
 exists dst,c -[tm]->* dst /\ reading n P (q+P+3+(m-h)) B dst.
Proof.
 intros d r h P K U H J G Q V Pay A.
 assert (L:128<=P) by (pose proof (proj1 (regPL k 1 ltac:(lia))) as F;change (976<=P) in F;lia).
 set (hs:=skipn h (passGaps d r u m)).
 destruct (remaining_marks k u m h G) as [Len T]. fold d r hs in Len,T.
 pose proof (paid_end k u (q+P+1) K U H ltac:(fold P;lia) Pay) as E.
 destruct (sweep_unit n P q c [sixGap P] P _ hs B (q+P+1) L ltac:(lia) ltac:(lia)
   ltac:(lia) ltac:(lia) T E (fun s=>paid_train P q s L Q ltac:(lia)) A) as (dst & Run & D).
 exists dst. replace (q+P+3+(m-h)) with (q+P+1+2+length hs) by lia. exact (conj Run D).
Qed.
