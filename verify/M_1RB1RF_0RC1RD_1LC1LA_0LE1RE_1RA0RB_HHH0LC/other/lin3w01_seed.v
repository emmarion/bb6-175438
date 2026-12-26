From L3 Require lin3e257_measured lin3e259_index lin3e504_hist lin3e659_bound lin3e663_drift lin3e664_prefix lin3e664_solid lin3e669_align lin3e669_origin lin3e671_law lin3e675_zero lin3e695_law lin3e695_low lin3e699_guard lin3e716_iter lin3e716_seed lin3e716_turn.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e659_bound lin3e663_drift lin3e664_solid lin3e664_prefix lin3e675_zero.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque wideMarker lin3e573_order.valueAt lin3e678_scale.dropScale lin3e227_upper.tollL.
From L3 Require Import lin3e716_turn lin3e716_iter lin3e257_measured lin3e259_index lin3e504_hist lin3e669_origin lin3e669_align lin3e671_law.
Local Open Scope nat_scope.
Local Opaque rootDate.
From L3 Require Import lin3e695_law lin3e695_low.
Local Open Scope nat_scope.
Local Opaque rootLen lin3e594_prefix.passGaps.
From L3 Require Import lin3e716_seed lin3e664_prefix lin3e699_guard.
Lemma first_keep k :
 let C:=rootDate k in let d:=lowD k 3 in let r:=lin3e504_hist.due k 0 in
 7<=k -> rootFirst k C -> forall t,canKeep d r (C+t) (savedCount d r C (markerAt 2 C) t).
Proof.
 intros C d r K X. pose proof (root_date k K) as F. fold C in F.
 destruct (bottom_ready k K) as [V A].
 pose proof (proj1 (proj2 (first_prefix k C K F))) as M.
 destruct (first_initial k C K X) as [J H].
 exact (keep_later d r C _ 0 V eq_refl A (bottom_long k C C K F (le_n _)) M J H (root_marks k C K F)).
Qed.
Theorem first_rows k :
 let C:=rootDate k in let q:=lastTurn k in
 let d:=lowD k 3 in let r:=lin3e504_hist.due k 0 in let h:=wideMarker d r q in
 7<=k -> rootFirst k C -> C<=q ->
 intact d r (S q) h /\ permit d r (S q) /\ h<=S q /\ fitsRow d r (S q) h /\
 forced d r (S q) /\ digitOK d r (S q).
Proof.
 intros C q d r h K X J.
 destruct (bottom_ready k K) as [V _].
 pose proof (first_keep k K X (S (q-C))) as Y. cbv zeta in Y. fold C d r in Y. cbn [savedCount] in Y.
 assert (E1:C+S (q-C)=S q) by (clear - J;lia). assert (E2:C+(q-C)=q) by (clear - J;lia).
 rewrite E1,E2 in Y.
 destruct Y as (M & Fit & Fo & Di & Pe).
 split;[exact (proj1 (proj2 (usable d r q V)))|]. exact (conj Pe (conj M (conj Fit (conj Fo Di)))).
Qed.
