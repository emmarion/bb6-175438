From L3 Require lin3e257_measured lin3e259_index lin3e504_hist lin3e659_bound lin3e663_drift lin3e663_rate lin3e669_align lin3e669_origin lin3e671_law lin3e695_low lin3e702_case lin3e715_mark lin3e716_iter lin3e716_seed lin3e718_law lin3e719_back lin3e719_init lin3e719_rewind.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e257_measured lin3e504_hist lin3e659_bound lin3e663_drift lin3e669_origin lin3e671_law.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque rootDate lin3e573_order.valueAt wideMarker.
From L3 Require Import lin3e716_iter lin3e259_index lin3e663_rate lin3e695_low lin3e669_align lin3e702_case lin3e715_mark lin3e716_seed lin3e718_law.
Local Open Scope nat_scope.
Local Opaque lin3e27_geo.lam2.
From L3 Require Import lin3e719_rewind lin3e719_init lin3e719_back.
Local Open Scope nat_scope.
Theorem whole_row k q :
 let C:=rootDate k in
 7<=k -> lowerBand k q -> wideRoom k q ->
 sweepable k C (markerAt 2 C) (S (q-C)).
Proof.
 intros C K H A.
 set (d:=lowD k 3). set (r:=due k 0).
 destruct (first_wide k q K H A) as [W B].
 destruct (first_initial k C K W) as [Fit F].
 pose proof (root_date k K) as R.
 pose proof (proj1 (proj2 (first_prefix k C K R))) as M.
 destruct (bottom_ready k K) as [V Rap].
 pose proof (keep_later d r C _ 0 V eq_refl Rap (bottom_long k C C K R (le_n _))
    M Fit F (root_marks k C K R)) as Next.
 pose proof (proj1 (preceding_count k q K H)) as E.
 pose proof (proj1 A) as L. fold C in L.
 intros a J. cbv zeta. fold C d r in E,B |- *.
 pose proof (Next a) as Y.
 pose proof (proj2 (drift d r (C+a) 0 (q-(C+a)) (proj1 V) (proj1 (proj2 (proj2 V)))
    eq_refl (proj1 (proj2 (proj2 Y))))) as I.
 replace (C+a+(q-(C+a))) with q in I by lia.
 assert (Z:0<wideMarker d r (C+a)) by lia.
 split;[exact Z|]. split;[|split;[exact Y|]].
 - destruct a as [|a];cbn [savedCount];[rewrite Nat.add_0_r;exact B|].
   pose proof (proj2 (next_bar d r (C+a) 0 (proj1 V) (proj1 (proj2 (proj2 V)))
     eq_refl (proj1 (proj2 (proj2 (Next a)))))) as D.
   change (retreat 0) with 17 in D. rewrite (Nat.add_succ_r C a) in Z |- *. lia.
 - destruct a as [|a];cbn [savedCount].
   + rewrite Nat.add_0_r. exact (initial_marks k K).
   + rewrite Nat.add_succ_r. exact (previous_valid k (C+a) K).
Qed.
