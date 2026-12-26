From L3 Require lin3e257_measured lin3e259_index lin3e504_hist lin3e548_cut lin3e663_drift lin3e669_align lin3e669_first lin3e669_origin lin3e670_initial lin3e675_zero lin3e695_edge lin3e695_law lin3e695_low lin3e696_return lin3e696_rise lin3e716_empty lin3e716_fields lin3e716_iter lin3e716_rear.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e663_drift lin3e675_zero.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e659_bound.wideMarker lin3e573_order.valueAt lin3e678_scale.dropScale lin3e227_upper.tollL.
From L3 Require Import lin3e716_rear lin3e716_iter lin3e257_measured lin3e259_index lin3e504_hist lin3e548_cut lin3e669_origin lin3e669_first lin3e669_align lin3e716_fields lin3e716_empty lin3e670_initial lin3e695_edge lin3e695_law lin3e695_low lin3e696_rise lin3e696_return.
Local Open Scope nat_scope.
Local Opaque rootLen lin3e594_prefix.passGaps.
Definition rootSeed k C u m B :=
 let d:=lowD k 3 in let r:=lin3e504_hist.due k 0 in let j:=markerAt 2 C in
 exists G a b T,rootFields k C G a b T /\
 let orig:=originalRear k G a b T in
 ((rootFirst k C /\ u=C /\ m=j /\ B=orig) \/
 (rootPays k C /\ rootLen k C=j /\ u=S C /\ m=j /\ B=paidRear d r C j orig) \/
 (rootEmpty k C /\ a=None /\ u=S C /\ m=S j /\ B=extraRear d r C j G b T)).
Lemma first_initial k C :
 let d:=lowD k 3 in let r:=lin3e504_hist.due k 0 in
 7<=k -> rootFirst k C -> fitsRow d r C (markerAt 2 C) /\ forced d r C.
Proof.
 intros d r K T. destruct (bottom_ready k K) as [V A].
 assert (B:fitsRow d r C (markerAt 2 C) /\ forced d r C).
 { pose proof (Nat.div_mod C 2 ltac:(lia)). pose proof (Nat.mod_upper_bound C 2 ltac:(lia)).
   pose proof (Nat.div_mod (C+1) 2 ltac:(lia)). pose proof (Nat.mod_upper_bound (C+1) 2 ltac:(lia)).
   destruct T as [T|[E T]].
   - pose proof (proj2 (first_iff d r C V A) T) as X. split;[|exact (forced_fit d r C A X)].
     unfold markerAt,fitsRow in *. destruct X as [X|[X P]];[left;lia|right;split;[lia|exact P]].
   - destruct (reached_bar d r C (C/2) (le_n _) T) as [P U].
     split;[left;unfold markerAt;lia|exact P]. }
 exact B.
Qed.
Lemma seed_ready k C u m B :
 let d:=lowD k 3 in let r:=lin3e504_hist.due k 0 in
 7<=k -> lin3e548_cut.firstOver k C -> rootSeed k C u m B ->
 C<=u<=S C /\ forall t,canKeep d r (u+t) (savedCount d r u m t).
Proof.
 intros d r K F (G & a & b & T & Fields & Case).
 destruct (bottom_ready k K) as [V A].
 pose proof (proj1 (proj2 (first_prefix k C K F))) as M.
 assert (Next:forall j,markerAt 2 C<=j<=S C ->
  forall t,canKeep d r (S C+t) (savedCount d r (S C) j t)).
 { intros j [P U]. destruct (root_next k C K F) as [W H].
   refine (keep_later d r (S C) j 0 V eq_refl A (bottom_long k C (S C) K F ltac:(lia))
    U _ H (root_later k C K F)).
   unfold fitsRow in *. fold d r in W. destruct W as [X|[X Y]];[left;lia|right;split;[lia|exact Y]]. }
 destruct Case as [(X & -> & -> & _)|[(_ & _ & -> & -> & _)|(_ & _ & -> & -> & _)]].
 - destruct (first_initial k C K X) as [J H]. split;[lia|].
   exact (keep_later d r C _ 0 V eq_refl A (bottom_long k C C K F (le_n _))
     M J H (root_marks k C K F)).
 - split;[lia|apply Next;lia].
 - split;[lia|apply Next;lia].
Qed.
