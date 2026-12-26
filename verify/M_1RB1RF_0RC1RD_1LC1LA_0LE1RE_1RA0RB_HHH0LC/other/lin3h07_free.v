From BusyCoq Require TM.
From Coq Require Import List Arith NArith ZArith Lia.
From L3 Require Import lin3e224_margin.
Import ListNotations.
From L3 Require Import lin3e223_cycle lin3e227_relay lin3e228_loop lin3e368_origin lin3e369_depth.
Local Open Scope Z_scope.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e221_loop lin3e223_place lin3e577_tick lin3e578_move lin3e582_flow lin3e583_pass lin3h05_origin lin3e614_free lin3e221_next lin3h07_young lin3h07_all.
Local Open Scope nat_scope.
Unset Nia Cache.
Unset Lia Cache.
Lemma earlier_roomO o n Q J : Q<=J -> roomAtO o n J -> roomAtO o n Q.
Proof. unfold roomAtO,margin,smallIndex,pairsO,indexO,countO. destruct o;cbn [origin];lia. Qed.
Theorem mature_upO o n Fb R Q z z' c :
 let ka:=level n in first_dateO o ka<=Q -> roomAtO o n Q ->
 freeAtO o n Fb R Q z c ->
 goesUp (upperP ka) (balanceAt ka (indexO o Q) (countO o Q)) z z' ->
 exists dst, c -[tm]->+ dst /\ freeAtO o n Fb R (S Q) z' dst.
Proof.
 intros ka D0 [J M] H T.
 rewrite (free_mature o n Fb R Q z c D0) in H.
 assert (W:window ka (indexO o Q) (countO o Q) 2)
   by exact (conj (current_rangeO o ka Q D0) (conj (le_n _) M)).
 pose proof (window_checks ka _ _ _ ltac:(unfold ka,level;lia) W 2 (le_n _)) as [A _].
 pose proof (window_both _ _ _ _ _ _ (proj1 H) (proj1 (proj2 (proj2 H))) W) as F.
 assert (U:upperStep ka (indexO o Q) (countO o Q) z z').
 { intros x y _. pose proof (T (Z.of_N (bigToken x y))) as L.
   rewrite N2Z.id in L. exact L. }
 assert (G2:gates ka (indexO o (S (S Q))) (countO o (S (S Q)))).
 { replace (indexO o (S (S Q))) with (indexO o Q+8*2) by (unfold indexO;lia).
   replace (countO o (S (S Q))) with (countO o Q+2*2) by (unfold countO;lia). exact A. }
 destruct (mature_step o n Fb Q _ z z' R c J F (le_n _) G2 U H) as (dst & Run & Mt).
 exists dst. split;[exact Run|].
 rewrite free_mature by (fold ka;lia). exact Mt.
Qed.
Theorem free_upO o n Fb R Q z z' c :
 let ka:=level n in (Q<first_dateO o ka -> origin o<=Q) -> roomAtO o n Q ->
 freeAtO o n Fb R Q z c ->
 goesUp (upperP ka) (balanceAt ka (indexO o Q) (countO o Q)) z z' ->
 exists dst, c -[tm]->+ dst /\ freeAtO o n Fb R (S Q) z' dst.
Proof.
 intros ka E Rm H T.
 destruct (lt_dec Q (first_dateO o ka)) as [D|D].
 2:{ exact (mature_upO o n Fb R Q z z' c ltac:(fold ka;lia) Rm H T). }
 specialize (E D). destruct o.
 - cbn [origin] in E. rewrite free_true in H. rewrite index_true,count_true in T.
   destruct (early_upT n Fb R Q z z' c E D H T) as (dst & Run & F).
   exists dst. rewrite free_true. exact (conj Run F).
 - rewrite free_regular in H. rewrite index_regular,count_regular in T.
   destruct (lin3e578_move.early_up n Fb R Q z z' c D H T) as (dst & Run & F).
   exists dst. rewrite free_regular. exact (conj Run F).
Qed.
Local Opaque freeAtO upperP.
Local Opaque goesUp roomAtO.
Theorem free_actionsF o n Fb R f Q h a p z b w c :
 (forall J, f J=balanceAt (level n) (indexO o J) (countO o J)) ->
 origin o<=Q -> roomAtO o n (Q+h-1) ->
 routeActions (upperP (level n)) f Q h a p z b p w ->
 freeAtO o n Fb R Q z c ->
 exists dst, c -[tm]->* dst /\ freeAtO o n Fb R (Q+h) w dst.
Proof.
 intro Hf. revert Q a z c. induction h as [|h IH];intros Q a z c Og L T H.
 - destruct T as (_ & _ & ->). exists c. rewrite Nat.add_0_r. split;[constructor|exact H].
 - destruct T as (d & i & t & V & B).
   assert (E:i=p) by (pose proof (actions_order _ _ _ _ _ _ _ _ _ _ B);
      pose proof (route_order _ _ _ _ _ _ _ _ V);lia). subst i.
   assert (Less:Q<=Q+S h-1) by (clear;lia).
   pose proof (earlier_roomO o n Q _ Less L) as Room.
   pose proof (flat_action _ _ _ _ _ _ _ _ V eq_refl) as Step.
   rewrite Hf in Step.
   destruct (free_upO o n Fb R Q z t c (fun _=>Og) Room H Step) as (s & P & F).
   replace (Q+S h) with (S Q+h) in * by lia.
   destruct (IH (S Q) _ _ _ (Nat.le_trans _ _ _ Og (Nat.le_succ_diag_r Q)) L B F) as (dst & U & A).
   exists dst. exact (conj (progress_evstep _ _ _ (progress_evstep_trans _ _ _ _ P U)) A).
Qed.
Lemma dateO_point o ka J : atDateO o ka J=balanceAt ka (indexO o J) (countO o J).
Proof. unfold atDateO. reflexivity. Qed.
Theorem free_actionsO o n Fb R Q h a p z b w c :
 origin o<=Q -> roomAtO o n (Q+h-1) ->
 routeActions (upperP (level n)) (atDateO o (level n)) Q h a p z b p w ->
 freeAtO o n Fb R Q z c ->
 exists dst, c -[tm]->* dst /\ freeAtO o n Fb R (Q+h) w dst.
Proof. exact (free_actionsF o n Fb R _ Q h a p z b w c (dateO_point o (level n))). Qed.
