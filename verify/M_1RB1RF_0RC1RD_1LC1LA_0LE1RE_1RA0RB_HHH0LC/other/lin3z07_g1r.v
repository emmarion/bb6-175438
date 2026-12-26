From Coq Require Import NArith ZArith Lia Bool.
From L3 Require Import lin3e53_e3 lin3e60_k5.
Local Open Scope N_scope.
Lemma win_e3 : ((N.shiftl 1 2000001 <=? e3_g) && (e3_g <=? N.shiftl 1 2100000)) = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
Lemma box_gen (g r : N) (B C : bool) a lo hi : lo+1 <= hi -> a < lo ->
 (B && (N.log2 (g-r) =? a) && C && (r <? g)) = true -> ((N.shiftl 1 (lo+1) <=? g) && (g <=? N.shiftl 1 hi)) = true ->
 N.shiftl 1 lo <= r /\ r <= N.shiftl 1 hi.
Proof.
 intros LH AL H W. apply andb_prop in H as [H H4]. apply andb_prop in H as [H _]. apply andb_prop in H as [_ H2].
 apply andb_prop in W as [W1 W2]. apply N.eqb_eq in H2. apply N.ltb_lt in H4. apply N.leb_le in W1,W2.
 rewrite !N.shiftl_1_l in *. rewrite N.add_1_r, N.pow_succ_r' in W1.
 assert (X:g-r < 2^(N.succ a)) by (rewrite <-H2; apply N.log2_spec; lia).
 assert (Y:2^(N.succ a) <= 2^lo) by (apply N.pow_le_mono_r; lia).
 lia.
Qed.
Theorem g1r_box : N.shiftl 1 2000000 <= g1r /\ g1r <= N.shiftl 1 2100000.
Proof. exact (box_gen e3_g g1r _ _ 23548 2000000 2100000 ltac:(lia) ltac:(lia) sizes_e3 win_e3). Qed.
Lemma at_least k : k <= 2000000 -> (N.shiftl 1 k <=? g1r) = true.
Proof.
 intro K. apply N.leb_le. eapply N.le_trans; [|exact (proj1 g1r_box)]. rewrite !N.shiftl_1_l. apply N.pow_le_mono_r; [discriminate|exact K].
Qed.
Lemma enough : (N.shiftl 1 30000 <=? g1r)%N=true. Proof. apply at_least. lia. Qed.
Lemma plenty : (N.shiftl 1 100000 <=? g1r)%N=true. Proof. apply at_least. lia. Qed.
Lemma long_rear : (N.shiftl 1 500000 <=? g1r)%N=true. Proof. apply at_least. lia. Qed.
Lemma double_rear : (N.shiftl 1 2000000 <=? g1r)%N=true. Proof. apply at_least. lia. Qed.
Lemma initial_ceiling : (g1r <=? N.shiftl 1 2100000)%N=true. Proof. apply N.leb_le. exact (proj2 g1r_box). Qed.
