From L3 Require Import c4_to_r14_win d18_to_d26_hand e0_to_e0_fastphi e15_to_e17_bval e19_to_e29_pass e9_to_e16_pi.
From BusyCoq Require Import Individual62.
From L3 Require lin3k_phi lin3b1_jump lin3s7_blk lin3e16_child lin3e9_inv.
Import lin3k_phi lin3b1_jump lin3d31_child lin3s7_blk lin3r14_win lin3r20_jumpc lin3e0_fastphi lin3e16_child lin3e17_abs lin3e19_land lin3e19_step
 lin3e19_chain.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
Local Open Scope N_scope.
Notation p4 k := (4 ^ N.of_nat k).
Lemma p4_pos k : 1 <= p4 k.
Proof. pose proof (N.pow_nonzero 4 (N.of_nat k) ltac:(lia)). lia. Qed.
Lemma p4_add a b : p4 (a + b) = p4 a * p4 b.
Proof. rewrite Nat2N.inj_add, N.pow_add_r. reflexivity. Qed.
Lemma p4_div a b : (a <= b)%nat -> N.divide (p4 a) (p4 b).
Proof. intro H. exists (p4 (b - a)). rewrite <- p4_add. f_equal. lia. Qed.
Lemma lowW_hi a k e : exists u, lowW e (a + k) = u ++ lowW e k.
Proof. eexists. apply lin3e9_inv.lowW_app. Qed.
Lemma low_exact e h : e mod 4=0 -> e<4^N.of_nat (S h) -> Tv (lowW e h)=e.
Proof.
 intros R B. pose proof (Tv_lowW e h) as T. rewrite R,N.add_0_r,N.mod_small in T by exact B. exact T.
Qed.
Lemma pairOf_nA d : d < 4 -> d <> 3 -> pairOf d <> pA.
Proof.
  intros H H3. unfold pairOf.
  destruct (N.eqb_spec d 0); [discriminate|]. destruct (N.eqb_spec d 1); [discriminate|].
  destruct (N.eqb_spec d 2); [discriminate|]. lia.
Qed.
Lemma top_space e n k : (1 <= k)%nat -> (e / p4 k) mod 4 <> 3 ->
  4 * N.of_nat n + 7 <= p4 k -> Tv (lowW e k) + 4 * N.of_nat n + 7 <= p4 (S k).
Proof.
  destruct k as [|k]; [lia|]. intros _ D H. rewrite lowW_S. cbn [Tv].
  pose proof (tdg_nA _ (pairOf_nA _ (N.mod_lt _ 4 ltac:(lia)) D)) as Top.
  pose proof (Tv_bnd (lowW e k)) as B. rewrite lowW_length in B |- *.
  rewrite (pow4_S (S k)). nia.
Qed.
(* A marked digit can only decrease this upper bound. No normal
   form of the suffix is needed for the extension argument. *)
Lemma sD_bound w : sD w <= 4*N.of_nat (length w).
Proof. induction w as [|x w IH]; [reflexivity|]. destruct x; cbn [length sD dlt]; lia. Qed.
Lemma extend_window u w n j : NF u -> (length u+j<=n)%nat -> length w=j -> okW w ->
  Tv w+4*N.of_nat n+7<=p4 (S j) -> okW (u++w).
Proof.
  intros F L <- H B. apply okW_crit2; [exact F|exact H|].
  pose proof (sD_bound (u++w)) as D. rewrite length_app in D. lia.
Qed.
Lemma window_prefix u e n j : NF u -> (length u + j <= n)%nat -> okW (lowW e j) ->
  Tv (lowW e j) + 4 * N.of_nat n + 7 <= p4 (S j) -> okW (u ++ lowW e j).
Proof. intros F L. exact (extend_window _ _ _ _ F L (lowW_length e j)). Qed.
Lemma okW_win e n j : (j <= n)%nat -> okW (lowW e j) -> Tv (lowW e j) + 4 * N.of_nat n + 7 <= 4 ^ N.of_nat (S j) ->
  okW (lowW e n).
Proof.
  intros Hjn Hok Hs. destruct (lowW_hi (n - j) j e) as [u E].
  replace (n - j + j)%nat with n in E by lia.
  pose proof (NF_lowW e n) as F. pose proof (lowW_length e n) as L.
  rewrite E in F, L |- *. apply NF_app in F. rewrite length_app, lowW_length in L.
  exact (window_prefix u e n j (proj1 F) ltac:(lia) Hok Hs).
Qed.
Theorem okW_low e N k : (1 <= k)%nat -> (k <= N)%nat -> (e / p4 k) mod 4 <> 3 -> okW (lowW e k) ->
  4 * N.of_nat N + 7 <= p4 k -> okW (lowW e N).
Proof. intros K L D H B. exact (okW_win e N k L H (top_space e N k K D B)). Qed.
Definition passWindow (n j : nat) (Y : Z) (g : N) : bool :=
  tchk n Y && Nat.leb 1 j && Nat.leb j n && negb ((Z.to_N Y / p4 j) mod 4 =? 3) &&
  okb (lowW (Z.to_N Y) j) && (4 * N.of_nat n + 7 <=? p4 j) && (5 <=? g).
Lemma passWindow_ok n j Y g : passWindow n j Y g = true ->
  (0 <= Y)%Z /\ Z.to_N Y mod 4 = 0 /\ Z.to_N Y < p4 (S n) /\
  okW (lowW (Z.to_N Y) n) /\ 5 <= g.
Proof.
  unfold passWindow, tchk. rewrite !andb_true_iff, negb_true_iff, !Nat.leb_le, !N.leb_le,
    N.ltb_lt, Z.leb_le, N.eqb_eq, N.eqb_neq.
  intros [[[[[[[[H0 H4] B] J] L] D] O] S] G].
  split; [exact H0|]. split; [exact H4|]. split; [exact B|]. split; [|exact G].
  exact (okW_low _ _ _ J L D (okb_ok _ O) S).
Qed.
Lemma lowW_0 k : lowW 0 k = repeat pD k.
Proof. induction k as [|k IH]; [reflexivity|]. rewrite lowW_S, IH. reflexivity. Qed.
Lemma lowW_D e k : N.divide (p4 (S k)) e -> lowW e k = repeat pD k.
Proof.
  intros [m ->]. rewrite lin3r20_jumpc.lowW_mod, N.Div0.mod_mul. apply lowW_0.
Qed.
Lemma okW_repD k : okW (repeat pD k).
Proof. induction k as [|k IH]; [exact I|]. cbn [repeat okW]. split; [exact IH | exact I]. Qed.
Lemma digit_D e k : N.divide (p4 (S k)) e -> (e / p4 k) mod 4 = 0.
Proof.
  intros [m ->]. rewrite pow4_S. replace (m * (4 * p4 k)) with (m * 4 * p4 k) by lia.
  rewrite N.div_mul by (pose proof (p4_pos k); lia). apply N.Div0.mod_mul.
Qed.
Lemma lowW_shift a j t : a mod 4 = 0 -> lowW (p4 t * a) (j + t) = lowW a j ++ repeat pD t.
Proof.
  intro Ha. induction t as [|t IH].
  - rewrite N.mul_1_l, Nat.add_0_r, app_nil_r. reflexivity.
  - rewrite pow4_S, <- N.mul_assoc, Nat.add_succ_r.
    rewrite <- (N.add_0_r (4 * (p4 t * a))), lin3z09_word.lowW_drop by lia.
    assert (E : (p4 t * a) mod 4 = 0).
    { rewrite N.Div0.mul_mod, Ha, N.mul_0_r. reflexivity. }
    rewrite E, IH, <- app_assoc. f_equal. change [pairOf 0] with [pD]. rewrite <- repeat_cons. reflexivity.
Qed.
Lemma NF_repD t : NF (repeat pD t).
Proof. induction t; [constructor|]. constructor; [reflexivity|assumption]. Qed.
Lemma okW_snocD w t : NF w -> okW w -> okW (w ++ repeat pD t).
Proof.
  intros Hn Hok. induction t as [|t IH]; [rewrite app_nil_r; exact Hok|].
  cbn [repeat]. rewrite repeat_cons, app_assoc. apply snoc_ok; [exact IH | apply NF_app; split; [exact Hn | apply NF_repD] | auto].
Qed.
Definition hOf (M : nat) (e : N) : N := 1 - e / p4 (S M).
Lemma dec_val M e : e mod 4 = 0 -> e < 2 * p4 (S M) ->
  (hOf M e = 0 \/ hOf M e = 1) /\ Tv (lowW e M) + hvO M (hOf M e) = e.
Proof.
  intros H4 Hlt. pose proof (p4_pos (S M)) as Hp.
  pose proof (Tv_lowW e M) as ET. rewrite H4, N.add_0_r in ET.
  pose proof (N.div_mod e (p4 (S M)) ltac:(lia)) as ED.
  assert (Hq : e / p4 (S M) < 2) by (apply N.Div0.div_lt_upper_bound; (clear - Hlt;lia)).
  unfold hOf, hvO. set (d := e / p4 (S M)) in *. set (pp := p4 (S M)) in *.
  assert (C : d = 0 \/ d = 1) by (clear - Hq d;lia).
  clearbody d pp. rewrite ET. clear - C ED. destruct C; subst d; lia.
Qed.
Lemma Tv_repD t : Tv (repeat pD t) = 0.
Proof. induction t as [|t IH]; [reflexivity|]. cbn [repeat Tv tdg]. rewrite IH. lia. Qed.
(* B D D can advance to C A B D in front of any ordinary tail.
   Checking the four digits avoids a separate argument for a run of Ds. *)
Lemma advance_BDD u v : NF u -> NF v -> okW (u ++ pB :: pD :: pD :: v) ->
  okW ((u ++ [pC; pA]) ++ pB :: pD :: v).
Proof.
  intros F V H. rewrite <- app_assoc. apply (okW_swap u _ _ F H).
  - cbn [app okGS]. destruct (okGS v) as [[l s]|] eqn:E; [|exact I].
    destruct (okGS_ok _ _ _ E) as (_ & _ & L & _). pose proof (LpN_pos (length v)).
    cbn [okG1]. destruct (N.leb_spec 1 (s + 3 * l + (4 * l + 1) - 1)); [split; lia|lia].
  - apply fzl_NF. repeat constructor. exact V.
Qed.
Definition Gq (q : nat) : N := match q with O => 6 | S _ => 6 * LpN q end.
Definition Hq (q : nat) : list N := match q with O => [] | S q' => gapsN q' ++ [6] end.
Lemma Hq_S q : Hq (S q) = Gq q :: Hq q.
Proof. cbn [Hq]. destruct q as [|q']; [reflexivity|]. rewrite gapsN_S. reflexivity. Qed.
Lemma sub_mod4 e x : 4 * x <= 4 * e -> (4 * e - 4 * x) mod 4 = 0.
Proof. intros _. rewrite <- N.mul_sub_distr_l, N.mul_comm. apply N.Div0.mod_mul. Qed.
Lemma num_step M e q' : e mod 4 = 0 -> e < 2 * p4 (S M) -> 2 * p4 (S (S q')) <= 4 * e ->
  okW (lowW (4 * e - 2 * p4 (S (S q'))) (S M)) ->
  ChOK (S (S M)) (hOf (S M) (4 * e - 2 * p4 (S (S q')))) (lowW (4 * e - 2 * p4 (S (S q'))) (S M) ++ [pDp]) (Gq q') (Hq q') ->
  ChOK (S M) (hOf M e) (lowW e M ++ [pDp]) (Gq (S q')) (Hq (S q')).
Proof.
  intros H4 Hlt Hge Hok HC. set (e' := 4 * e - 2 * p4 (S (S q'))) in *.
  assert (H4' : e' mod 4 = 0).
  { unfold e'. rewrite (pow4_S (S q')). replace (2 * (4 * p4 (S q'))) with (4 * (2 * p4 (S q'))) by lia.
    apply sub_mod4. rewrite (pow4_S (S q')) in Hge. lia. }
  assert (Hlt' : e' < 2 * p4 (S (S M))) by (rewrite (pow4_S (S M)); unfold e'; lia).
  destruct (dec_val M e H4 Hlt) as [Hh Ev]. destruct (dec_val (S M) e' H4' Hlt') as [Hh' Ev'].
  rewrite Hq_S. cbn [ChOK]. exists (hOf (S M) e'), (lowW e' (S M)).
  split; [apply NF_lowW|]. split; [exact Hok|]. split; [apply lowW_length|]. split; [exact Hh'|].
  split; [cbn [Gq]; pose proof (LpN_pos (S q')); (clear - H e';lia)|]. split; [|exact HC].
  rewrite (nfrz_Dp _ (NF_lowW e M)), (hvO_S M (hOf M e)), Tv_app. cbn [length Tv tdg Gq]. change (4 ^ N.of_nat 1) with 4.
  pose proof (LpN_q (S q')) as HL. assert (Ee : e' = 4 * e - 2 * p4 (S (S q'))) by reflexivity. clear - Ee Ev Ev' H4 H4' HL Hge e';lia.
Qed.
Lemma p4_mono a b : (a <= b)%nat -> p4 a <= p4 b.
Proof. intro H. apply N.pow_le_mono_r; lia. Qed.
