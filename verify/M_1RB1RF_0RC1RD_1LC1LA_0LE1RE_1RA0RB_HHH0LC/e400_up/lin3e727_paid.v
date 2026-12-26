From BusyCoq Require TM.
From L3 Require lin3e20_zone lin3e223_place lin3e227_upper lin3e38_lvl lin3e437_six lin3e525_tick lin3e554_source lin3e573_order lin3e594_prefix lin3e653_start lin3e659_bound lin3e714_train lin3e715_saved lin3e716_rear lin3e725_tag lin3e726_paid lin3e727_object lin3e727_six lin3r_rules.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e20_zone lin3e38_lvl lin3e223_place lin3e227_upper lin3e525_tick lin3e573_order lin3e659_bound lin3e714_train lin3e715_saved lin3e716_rear.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e671_law.rootDate valueAt wideMarker.
From L3 Require Import lin3e594_prefix lin3e437_six lin3e554_source lin3e653_start lin3e725_tag lin3e726_paid lin3e727_six lin3e727_object.
Local Open Scope nat_scope.
Local Opaque horizonX initialUpper.
Lemma second_remaining k u m j :
 let gs:=skipn j (passGaps (secondD k) (initialUpper k) u m) in
 pricesFit (secondD k) (initialUpper k) u m -> length gs=m-j /\ Forall (taggedGap ((Pnx (upperP k)))) gs.
Proof.
 intros gs [L G]. split;[unfold gs;now rewrite length_skipn,L|].
 rewrite <-(firstn_skipn j _) in G. apply Forall_app in G. exact (proj2 G).
Qed.
Lemma second_strip_paid n f k u m B q c :
 let d:=secondD k in let r:=initialUpper k in let h:=wideMarker d r u in let P:=(Pnx (upperP k)) in
 7<=k -> horizonX k<=u -> 0<h -> h<m -> pricesFit (secondD k) (initialUpper k) u m ->
 64<=q -> q+P+4+(m-h)<=limit P ->
 (tollL P<=valueAt d r u h)%Z ->
 scanning n 10 f P q (paidRear d r u h (remainderAt d r u m h B)) c ->
 exists dst,c -[tm]->* dst /\ scanning n 10 false P (q+P+3+(m-h)) B dst.
Proof.
 intros d r h P K U H J G Q V Pay A.
 assert (L:128<=P) by (pose proof (proj1 (regPL k 2 ltac:(lia))) as F;change (976<=P) in F;lia).
 set (hs:=skipn h (passGaps d r u m)).
 destruct (second_remaining k u m h G) as [Len T]. fold d r hs in Len,T.
 pose proof (second_paid_end k u (q+P+1) K U H ltac:(fold P;lia) Pay) as E.
 destruct (scan_unit n 10 f P q c [sixGap P] P _ hs B (q+P+1) ltac:(lia) L ltac:(lia) ltac:(lia)
   ltac:(lia) ltac:(lia) T E (fun s=>whole_train 10 f P q s ltac:(lia) L Q ltac:(lia)) A) as (dst & Run & D).
 exists dst. replace (q+P+3+(m-h)) with (q+P+1+2+length hs) by lia. exact (conj Run D).
Qed.
