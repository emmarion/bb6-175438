From L3 Require Import b2_to_e25_far2 c1_to_z09_fold e105_to_e707_train e111_to_e612_bound e138_to_e758_atom e206_to_e742_upper e409_to_h50_bridge
 e426_to_f44_endv e472_to_e741_even e476_to_e683_wake e491_to_e706_join e51_to_e111_item e51_to_e93_frz e601_to_zh2_arm e687_to_x04_spent
 e714_to_x04_gap e741_to_v11_wordall e742_to_v05_band e74_to_e196_spill e84_to_e714_step e84_to_zq_form e93_to_e612_life.
(* The end of a top sweep at route zero (level 7's entry, whose reserve lies in range): what lin3v05_end.entW asks. *)
From L3 Require lin3e476_step.
From Coq Require Import List Arith Lia NArith ZArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require lin3e599_paid lin3r_rules lin3e221_loop lin3e213_train lin3e472_return lin3e93_sweep.
Import lin3e111_conv lin3e123_tg lin3e206_toll lin3e608_map lin3e608_transfer lin3e618_gap lin3e707_cost lin3e714_reserve lin3e599_paid lin3r_rules
 lin3b2_rle lin3e51_sweepv lin3e96_ind lin3e107_cfold lin3e111_marg lin3e608_fold lin3e714_train lin3e740_train lin3e93_frz lin3e626_kind
 lin3e741_train lin3e740_test lin3e684_advance lin3e221_loop lin3e757_bound lin3e756_wide lin3e618_counter lin3e216_room lin3e213_train lin3e681_map
 lin3e769_width lin3e606_gate lin3e472_entry lin3e472_return lin3e93_sweep.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque p4 BQ lin3e107_sweep.vfrzX vmk vend paidEnd.
Definition holds m u := lin3e502_close.reserve_fits m true u /\ 64<=u /\ lin3e573_guard.nextHeight (level m)+3<=lin3e476_step.reserve_at true u.
Theorem frozen_core r m q I W G a P b :
 let src:=counted m (K1,[],q,I) W G a (fun x=>x) in let T:=a+cl K1 [] W+N.to_nat G in
 (1<=r<=r)%Z -> 3<=m -> 128<=P -> q<=limit P -> paidEnd m q -> holds m q ->
 margin r (p4 P) K1 0 q b (K1,[],q,I) -> Rep (K1,[],q,I) W G -> c0 -[tm]->+ src ->
 exists dst,src -[tm]->+ dst /\ Z.of_nat (outGap m true q T I)=entryGap m true q T I /\ LevelInv m true q (outGap m true q T I) (outDigit true T I) dst.
Proof.
 intros src T Rr M L U D (F & Q & N) A R B.
 destruct (lin3v11_word.freeze_budgetG r m q I P b Rr L Q U D A) as (X & Low).
 destruct (freeze_return m q I W G a Q X R) as (pay & E & Run). fold T in E.
 destruct (lin3e741_even.frozen_both m pay q (3*p4 (q-17)) ltac:(pose proof (p4_pos (q-17));lia) ltac:(lia)) as (gd & Path & Eq & Room).
 pose proof (progress_trans _ _ _ _ Run Path) as Step.
 pose proof (lin3e606_map.frozen_residue m q (Z.of_nat T+I) pay gd E Eq) as Digit.
 rewrite mark_digit,finite_charge in Digit.
 assert (J:Z.of_nat gd=entryGap m true q T I) by (unfold entryGap,foldChange;lia).
 assert (K:outGap m true q T I=gd) by (unfold outGap;rewrite <-J;apply Nat2Z.id).
 eexists. split;[exact Step|]. rewrite K. split;[exact J|].
 exact (conj M (conj (progress_trans _ _ _ _ B Step) (conj F (conj Room (conj eq_refl (conj N Digit)))))).
Qed.
Theorem word_zero r m P q p b R c :
 let u:=bareEnd q p in let k:=level m in let e:=lin3e584_plan.altitude k 1 in
 (1<=r<=r)%Z -> 3<=m -> trainRoom P q p -> paidEnd m u -> holds m u ->
 c0 -[tm]->+ c -> suffix PlainB p=den R 0inf -> 7<=k -> P+8<=e -> u+5<=e -> lin3e690_price.affordable k 0 true u ->
 lin3i44_wake.measuredRearR r e m P q b R c ->
 exists dst T I,c -[tm]->+ dst /\ Wide m true u (outGap m true u T I) (outDigit true T I) 0 Outer dst.
Proof.
 intros u k0 e Rr M Room Pay Size Start Tail K7 Pe Ue Af H.
 destruct (lin3i44_wake.measure_wakeR r _ m P q p b R c ltac:(lia) Room Tail H) as (mid & S0 & s & W & G & t & F & A & -> & Cap).
 destruct (lin3i42_word.wake_trainR r _ _ _ _ ltac:(lia) Room F) as (a & E & B).
 destruct (vobjXC_ok s (lastTrain P p) a E W G A (Lpin m) t 0inf) as (W1 & G1 & t1 & Rep0 & Run & Eq).
 assert (V:fbehind (S p) 0 0inf=objsV [lastTrain P p] 0inf).
 { unfold fbehind,lastTrain. cbn [objsV map]. rewrite !lin3e44_reach.zeros_blank,dts_dtsN. reflexivity. }
 unfold counted in S0. rewrite V in S0.
 pose proof (evstep_trans _ _ _ _ S0 Run) as Path.
 pose proof (word_length P q p Room) as WL. destruct Room as (L & D & Q & U).
 assert (Y:u<=limit P) by (unfold u,bareEnd,limit in *;rewrite Nat.pow_2_r in U|-*;nia).
 destruct a as [[[kind hd] y] I].
 assert (K:kind=K1 /\ hd=[] /\ y=u).
 { destruct B as [ (K & L0 & J & _) _]. destruct hd;[auto|discriminate]. }
 destruct K as (-> & -> & ->).
 destruct (frozen_core r m u I W1 G1 t1 P _ Rr M ltac:(lia) Y Pay Size B Rep0 (progress_evstep_trans _ _ _ _ Start Path)) as (dst & Move & Eg & Inv).
 set (T:=span (K1,[],u,I) W1 G1 t1).
 exists dst,T,I. split;[exact (evstep_progress_trans _ _ _ _ Path Move)|].
 change (t1+cl K1 [] W1+N.to_nat G1) with T in Eg,Inv.
 split;[exact Inv|]. split;[reflexivity|]. split;[exact K7|]. split;[exact Af|].
 assert (TB:(Z.of_nat T<=p4 (e-4))%Z).
 { pose proof (compare_p4 (S (S (S P))) (e-5) ltac:(lia)) as X. rewrite !fourS in X.
   unfold T,span in *. rewrite Eq. rewrite fbL_len in Cap. cbn [lastTrain olen1]. rewrite Nat2N.id.
   replace (e-4) with (S (e-5)) by lia. rewrite fourS. lia. }
 pose proof (counter_bound s W G t _ _ K1 [] u I A (vobjXC_ok _ _ _ E)) as IB.
 pose proof (lin3e618_room.change_cap true u). pose proof (lin3e687_gate.contact_increases (level m) 0).
 pose proof (proj1 (lin3v05_band.inner_closed _ _ _ _) Af) as Lo. cbv beta iota in Lo.
 pose proof (lin3e618_low.small_offset m u (lin3e618_low.contact_floor m true u ltac:(change (lin3e597_height.contactHeight (level m)) with (lin3e687_row.dbAt (level m) 0);unfold lin3e476_step.reserve_at;fold k0;lia))) as So.
 pose proof (lin3e618_room.total_room u e T Ue TB) as Tr.
 rewrite Eg. unfold entryGap. fold k0 e. lia.
Qed.
