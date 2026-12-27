(* 6 former files, each a module of its old name. *)
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import e105_to_e107_skel e105_to_e608_balance e111_to_e612_bound e138_to_e758_atom e197_bounds_to_dash e206_to_e742_upper
 e22_to_e55_even e409_to_h50_bridge e491_to_e706_join e74_to_e196_spill e74_to_e84_seq e84_to_zq_form.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3e472_entry.
Import List lin3r_rules lin3r_round lin3b1_jump lin3e91_chain lin3e35_kap lin3e25_body lin3e96_ind lin3e123_tg lin3e51_wakef lin3e206_toll
 lin3e197_guard lin3e197_bounds lin3e197_dash lin3e358_entry lin3e472_return lin3e111_conv lin3e105_skel lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma cover_toll m a gd d :
 credit m+d<=Z.of_N a ->
 Z.of_nat gd=minGap m+(Z.of_N a-thrD m) -> room_after m gd d.
Proof.
 intros A G k K. set (ka:=(S (S m)+2)%nat) in *. set (p:=P0K ka) in *.
 pose proof (toll_ceiling _ _ (enabled ka 0 k ltac:(unfold ka;lia) ltac:(lia) K)) as T.
 pose proof (proj1 (range0 m)) as E. unfold credit in A. fold ka p in A. fold p in T.
 change (0<=minGap m) in E. lia.
Qed.
Lemma frozen_entry m a q d : Nat.odd m=true -> 0<=d -> credit m+d<=Z.of_N a ->
 exists gd, return_from m q a -[tm]->+
 DthAt (S m) (Fb1R (S m)) false gd (frozen_tail q) /\
 Z.of_nat gd=minGap m+(Z.of_N a-thrD m) /\ room_after m gd d.
Proof.
 intros O D A. assert (H:Nat.even m=false) by (unfold Nat.odd in O;now apply negb_true_iff).
 assert (J:thrD m<=Z.of_N a).
 { unfold credit in A. pose proof (p4_pos (S (wide (P0K (S (S m)+2))))). lia. }
 set (X:=[S1] *> rs (T1::fzr (q-1)) ([S1] *> 0inf)).
 assert (F:lin3e25_body.Fin X).
 { unfold X. apply lin3e25_body.Fin_app. rewrite rs_flat. apply lin3e25_body.Fin_app.
   apply (lin3e25_body.Fin_app [S1]). exact (lin3e25_body.Fin_den []). }
 destruct (pinch_death_o m _ 0 X J F O) as (gd & E & R).
 pose proof (eq_trans E (regular_gap m _ J)) as G.
 exists gd. split;[|exact (conj G (cover_toll m a gd d A G))].
 rewrite DthAt_Or by exact (evS_t m H). exact R.
Qed.
Lemma spare q : (64<=q)%nat -> p4 (q-16)=4*p4 (q-17).
Proof. intro H. replace (q-16)%nat with (S (q-17)) by lia. apply p4S'. Qed.
End lin3e472_entry.

Module lin3e605_dispatch.
Import lin3e605_split lin3e476_step lin3e401_scale lin3e597_height lin3e584_plan lin3e93_sweep.
Definition inRange k bare j gd :=
 let p:=contactHeight k in let e:=altitude k 1 in
 p+3<=reserve_at bare j /\ (Z.of_nat gd<=p4 (e-3))%Z /\ far_scale e (farSize bare j).
End lin3e605_dispatch.

Module lin3e618_gap.
Import lin3e197_guard lin3r_rules lin3e221_loop lin3e476_step lin3e606_gate lin3e93_sweep lin3e84_seq lin3e606_map lin3e573_guard lin3e358_entry
 lin3e472_entry lin3e472_return lin3e91_sweep lin3e91_chain lin3e111_conv.
Definition foldChange (bare:bool) q :=
 ((if bare then -6 else p4 (S q)-1)-4*Z.of_nat q)%Z.
Definition entryGap m bare q total I :=
 (Z.of_nat total+I+foldChange bare q+minGap m-thrD m)%Z.
Definition stampedGap m (bare:bool) q t :=
 ((if bare then t-4*Z.of_nat q-6 else 7+t)+minGap m-thrD m)%Z.
Theorem sweep_amount m bare u t src :
 3<=m -> c0 -[tm]->+ src -> stamped m bare u t src ->
 nextHeight (level m)+3<=reserve_at bare u ->
 exists gd dst,src -[tm]->+ dst /\
 Z.of_nat gd=stampedGap m bare u t /\ LevelInv m bare u gd (nextMark bare t (tAS m)) dst.
Proof.
 intros N B Gate. revert B. destruct Gate as [q c R F A|q c r I W G n R O Q C Cost F Rep0]; intros B L.
 - destruct (enter_regular m q c (3*p4 (reserve_at false q)) (nonnegative_scale _) F A)
     as (gd & Run & E & Room).
   exists gd. eexists. split;[exact Run|].
   split;[unfold stampedGap,aO in *;rewrite N2Z.inj_add in E;change (Z.of_N (4+3*1)) with 7%Z in E;lia|].
   exact (conj N (conj (progress_trans _ _ _ _ B Run) (conj R (conj Room
      (conj eq_refl (conj L (marker_residue m c gd E))))))).
 - destruct (bare_fit _ _ _ _ _ Q C F) as (J & Eq & H & P).
   injection Eq as J0. subst J.
   destruct (freeze_return m q I W G n Q H Rep0) as (a & D & Run).
   rewrite (spare _ Q) in P. pose proof (p4_pos (q-17)).
   destruct (frozen_entry m a q (3*p4 (q-17)) O ltac:(lia) ltac:(lia)) as (gd & X & E & Room).
   pose proof (progress_trans _ _ _ _ Run X) as T.
   exists gd. eexists. split;[exact T|].
   split;[unfold stampedGap;lia|].
   exact (conj N (conj (progress_trans _ _ _ _ B T) (conj R (conj Room
      (conj eq_refl (conj L (frozen_residue m q _ a gd D E))))))).
Qed.
End lin3e618_gap.

Module lin3e618_range.
Import lin3e197_guard lin3e221_loop lin3e476_step lin3e584_plan lin3e597_height lin3e605_dispatch lin3e605_split lin3e93_sweep lin3e91_chain
 lin3e618_gap.
Local Opaque p4 minGap thrD.
Lemma lower_auto k bare q :
 contactHeight k+3<=reserve_at bare q ->
 10<=farSize bare q /\ altitude k 1<=3*farSize bare q.
Proof.
 intro H. destruct (first_cost k) as [A B].
 unfold farSize,reserve_at in *. destruct bare;lia.
Qed.
Definition sizeLimit (bare:bool) e := e-(if bare then 5 else 4).
Lemma range_test k bare q gd :
 let e:=altitude k 1 in
 inRange k bare q gd <->
 contactHeight k+3<=reserve_at bare q /\ q<=sizeLimit bare e /\
 (Z.of_nat gd<=p4 (e-3))%Z.
Proof.
 intros e. split.
 - intros (H & G & _ & _ & F).
   split;[exact H|]. split;[|exact G]. unfold sizeLimit,e. unfold farSize in F. destruct bare;lia.
 - intros (H & F & G). split;[exact H|]. split;[exact G|].
   destruct (lower_auto k bare q H) as [A B]. split;[exact A|]. split;[exact B|].
   unfold sizeLimit,e in F. unfold farSize in *. destruct bare;lia.
Qed.
End lin3e618_range.

Module lin3e618_room.
Import lin3e221_loop lin3e476_step lin3e584_plan lin3e597_height lin3e93_sweep lin3e111_conv lin3e608_fold lin3e618_gap lin3e213_train lin3e216_room
 lin3e618_range lin3e618_counter lin3e618_low.
Local Opaque p4 lin3e197_guard.minGap lin3e91_chain.thrD contactHeight altitude lin3e573_guard.nextHeight lin3e35_kap.P0K.
Lemma change_cap bare q : (foldChange bare q<=p4 (S q))%Z.
Proof. unfold foldChange. pose proof (p4_pos (S q)). destruct bare;lia. Qed.
Lemma total_room q e total :
 q+5<=e -> (Z.of_nat total<=p4 (e-4))%Z ->
 (Z.of_nat total+3*p4 (S q)<=p4 (e-3))%Z.
Proof.
 intros H U. pose proof (compare_p4 (S q) (e-4) ltac:(lia)).
 replace (e-3) with (S (e-4)) by lia. rewrite (fourS (e-4)). lia.
Qed.
End lin3e618_room.

Module lin3e741_even.
Import List lin3r_rules lin3r_round lin3b1_jump lin3e91_chain lin3e35_kap lin3e25_body lin3e96_ind lin3e51_wakef lin3e206_toll lin3e197_guard
 lin3e197_dash lin3e358_entry lin3e472_return lin3e111_conv lin3e472_entry.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma frozen_both m a q d : 0<=d -> credit m+d<=Z.of_N a ->
 exists gd, return_from m q a -[tm]->+
 DthAt (S m) (Fb1R (S m)) false gd (frozen_tail q) /\
 Z.of_nat gd=minGap m+(Z.of_N a-thrD m) /\ room_after m gd d.
Proof.
 intros D A. destruct (Nat.odd m) eqn:O;[exact (frozen_entry m a q d O D A)|].
 assert (H:Nat.even m=true) by (unfold Nat.odd in O;now apply negb_false_iff).
 assert (J:thrD m<=Z.of_N a).
 { unfold credit in A. pose proof (p4_pos (S (wide (P0K (S (S m)+2))))). lia. }
 set (X:=[S1] *> rs (T1::fzr (q-1)) ([S1] *> 0inf)).
 assert (F:lin3e25_body.Fin X).
 { unfold X. apply lin3e25_body.Fin_app. rewrite rs_flat. apply lin3e25_body.Fin_app.
   apply (lin3e25_body.Fin_app [S1]). exact (lin3e25_body.Fin_den []). }
 destruct (pinch_death_e m _ 0 X J F H) as (gd & E & R).
 pose proof (eq_trans E (regular_gap m _ J)) as G.
 exists gd. split;[|exact (conj G (cover_toll m a gd d A G))].
 rewrite DthAt_Er by exact (evS_f m H). exact R.
Qed.
End lin3e741_even.
