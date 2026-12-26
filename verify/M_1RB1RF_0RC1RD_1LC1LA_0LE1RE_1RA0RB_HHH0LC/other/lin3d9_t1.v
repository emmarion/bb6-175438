From L3 Require lin3c3_marker lin3k_phi.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_round lin3t_round lin3d2_closure.
From Coq Require Import List Arith Lia.
Import ListNotations.
Local Open Scope nat_scope.
Module MK := lin3c3_marker.
Notation enc6 := lin3k_phi.enc.
Notation dt := lin3k_phi.dt.
Lemma dt_S d : dt (S d) = repeat Tp d ++ [T1].
Proof. reflexivity. Qed.
Lemma tl0_dt d Z : 1 <= d -> tl0 (dt d ++ Z) = dt (d - 1) ++ Z.
Proof. intro H. destruct d as [|[|d]]; [lia | reflexivity | reflexivity]. Qed.
Lemma nz_dt d Z : 1 <= d -> nz (dt d ++ Z) = true.
Proof. intro H. destruct d as [|[|d]]; [lia | reflexivity | reflexivity]. Qed.
Lemma wstep_dt t d Z : 2 <= t -> 1 <= d -> wstep t (dt d ++ Z) = dt (t - 1) ++ dt (d - 1) ++ Z.
Proof.
  intros Ht Hd. unfold wstep. rewrite tl0_dt by exact Hd.
  replace (t - 1) with (S (t - 2)) by lia. rewrite dt_S, <- app_assoc. reflexivity.
Qed.
Lemma walk_cons_dt t L d Z : 2 <= t -> 1 <= d ->
  walk (t :: L) (dt d ++ Z) = option_map (fun P => P ++ dt (d - 1) ++ Z) (walk L (dt (t - 1))).
Proof.
  intros Ht Hd. cbn [walk]. rewrite nz_dt by exact Hd.
  replace (2 <=? t) with true by (symmetry; apply Nat.leb_le; exact Ht). cbn [andb].
  rewrite wstep_dt by assumption. apply walk_app. destruct (t - 1) as [|k]; [discriminate | destruct k; discriminate].
Qed.
Lemma enc_snoc2 F a : enc6 (F ++ [a; 0]) = (enc6 F ++ dt a) ++ [T0].
Proof. rewrite lin3k_phi.enc_app. cbn [lin3k_phi.enc]. rewrite app_nil_r, app_assoc. reflexivity. Qed.
Lemma enc1 x : enc6 [x] = dt x.
Proof. cbn [lin3k_phi.enc]. apply app_nil_r. Qed.
Lemma walk_step t L R : 2 <= t -> nz R = true -> walk (t :: L) R = walk L (wstep t R).
Proof.
  intros Ht HR. cbn [walk]. rewrite HR. replace (2 <=? t) with true by (symmetry; apply Nat.leb_le; exact Ht).
  reflexivity.
Qed.
Lemma repeat_S_end (x : rt) k : repeat x (S k) = repeat x k ++ [x].
Proof. induction k as [|k IH]; [reflexivity|]. cbn [repeat app] in *. f_equal. exact IH. Qed.
Lemma last_app_ne (A B : list rt) d : B <> [] -> last (A ++ B) d = last B d.
Proof.
  intro HB. induction A as [|a A IH]; [reflexivity|]. cbn [app].
  rewrite <- IH. destruct (A ++ B) eqn:E; [apply app_eq_nil in E as [_ E]; contradiction | reflexivity].
Qed.
Lemma last_wstep t R : last R Tp <> Tp -> last (wstep t R) Tp <> Tp.
Proof.
  intro H. unfold wstep. rewrite last_app_ne by discriminate.
  destruct R as [|x [|y R]]; [cbn in H; congruence | destruct x; cbn in *; congruence |].
  destruct x; cbn [tl0]; change (last (T1 :: ?a :: ?b) Tp) with (last (a :: b) Tp); try exact H;
    cbn [last] in H |- *; exact H.
Qed.
Lemma last_walk L : forall R P, walk L R = Some P -> last R Tp <> Tp -> last P Tp <> Tp.
Proof.
  induction L as [|t L IH]; intros R P Hw HR; cbn [walk] in Hw; [inversion Hw; subst; exact HR|].
  destruct (andb (2 <=? t) (nz R)); [|discriminate]. apply (IH _ _ Hw). apply last_wstep. exact HR.
Qed.
Lemma last_dt d : last (dt d) Tp <> Tp.
Proof. destruct d as [|d]; [discriminate|]. rewrite dt_S, last_app_ne by discriminate. discriminate. Qed.
Lemma dt_ne d : dt d <> [].
Proof. destruct d; cbn; [discriminate | intro E; apply app_eq_nil in E as [_ E]; discriminate]. Qed.
Lemma last_enc D : D <> [] -> last (enc6 D) Tp <> Tp.
Proof.
  intro HD. destruct (exists_last HD) as [D' [d E]]; subst D. rewrite lin3k_phi.enc_app. cbn [lin3k_phi.enc].
  rewrite app_nil_r, last_app_ne by apply dt_ne. apply last_dt.
Qed.
Lemma last_snoc_Tp (A : list rt) : last (A ++ [Tp]) Tp = Tp.
Proof. rewrite last_app_ne by discriminate. reflexivity. Qed.
Lemma dt_shift P Q d e : 1 <= d -> 1 <= e -> last P Tp <> Tp -> last Q Tp <> Tp ->
  P ++ dt d = Q ++ dt e -> P ++ dt (d - 1) = Q ++ dt (e - 1).
Proof.
  intros Hd He HP HQ E. destruct d as [|d]; [lia|]. destruct e as [|e]; [lia|].
  rewrite !dt_S, !app_assoc in E. apply app_inj_tail in E as [E _].
  replace (S d - 1) with d by lia. replace (S e - 1) with e by lia.
  destruct d as [|d]; destruct e as [|e]; try change (repeat Tp 0) with (@nil rt) in E; rewrite ?app_nil_r in E.
  - subst. reflexivity.
  - exfalso. subst P. rewrite repeat_S_end, app_assoc, last_snoc_Tp in HP. congruence.
  - exfalso. subst Q. rewrite repeat_S_end, app_assoc, last_snoc_Tp in HQ. congruence.
  - rewrite !repeat_S_end, !app_assoc in E. apply app_inj_tail in E as [E _].
    rewrite !dt_S, !app_assoc, E. reflexivity.
Qed.
Theorem t1_g1_out X Y E a : roundT X t1 = Some (Y, t1, 4) -> Y = enc6 (2 :: E ++ [a; 0]) -> 1 <= a ->
  MK.mcontact X t1 1 = Some (enc6 (2 :: E ++ [a - 1; 2; 0; 0]), t1, 4).
Proof.
  intros HR EY Ha. subst Y.
  destruct (rt_c4 X t1 _ t1 4 ltac:(right; reflexivity) HR ltac:(lia)) as (W & s & K' & EX & Hs & Hw & _ & _).
  pose proof (MK.end_stack W _ Hs) as HF. pose proof (MK.goodB_end W _ Hs) as HG.
  inversion HF as [|? ? _ HF1]; subst. inversion HF1 as [|? ? Hs2 HF2]; subst.
  assert (Ews : wstep (S s) [T1] = dt s ++ [T0]).
  { unfold wstep. cbn [tl0]. destruct s as [|s]; [lia|]. replace (S (S s) - 2) with s by lia.
    rewrite dt_S, <- app_assoc. reflexivity. }
  cbn [walk] in Hw. replace (2 <=? S s) with true in Hw by (symmetry; apply Nat.leb_le; lia).
  cbn [andb nz] in Hw. rewrite Ews in Hw.
  destruct K' as [|t K''].
  - exfalso. cbn [walk] in Hw. inversion Hw as [E1]. cbn in HG. destruct HG as [_ HG].
    destruct s as [|[|[|s]]]; try lia. cbn in E1. discriminate E1.
  - inversion HF2 as [|? ? Ht _]; subst.
    rewrite (walk_cons_dt t K'' s [T0] Ht ltac:(lia)) in Hw.
    destruct (walk K'' (dt (t - 1))) as [P|] eqn:HP; [|discriminate]. cbn in Hw. inversion Hw as [E1]; clear Hw.
    cbn [MK.mcontact]. rewrite Hs. cbn [MK.mend].
    replace (repeat Tp 2 ++ [T1; T0; T0]) with (dt 3 ++ [T0; T0]) by reflexivity.
    rewrite (walk_step s (t :: K'') (dt 3 ++ [T0; T0])) by (reflexivity || lia).
    rewrite (wstep_dt s 3 [T0; T0]) by lia. change (dt (3 - 1) ++ [T0; T0]) with [Tp; T1; T0; T0].
    rewrite (walk_cons_dt t K'' (s - 1) [Tp; T1; T0; T0] Ht ltac:(lia)), HP. cbn [option_map MK.omap3].
    assert (HLP : last P Tp <> Tp).
    { apply (last_walk K'' (dt (t - 1)) P HP). apply last_dt. }
    assert (HLQ : last (enc6 (2 :: E)) Tp <> Tp) by (apply last_enc; discriminate).
    assert (E2 : P ++ dt (s - 1) = enc6 (2 :: E) ++ dt a).
    { assert (EY : (P ++ dt (s - 1)) ++ [T0] = (enc6 (2 :: E) ++ dt a) ++ [T0])
        by (rewrite <- app_assoc, E1, <- enc_snoc2; reflexivity).
      apply app_inj_tail in EY as [EY _]. exact EY. }
    pose proof (dt_shift P _ (s - 1) a ltac:(lia) Ha HLP HLQ E2) as E3.
    replace (2 :: E ++ [a - 1; 2; 0; 0]) with ((2 :: E) ++ [a - 1] ++ [2; 0; 0]) by reflexivity.
    rewrite !lin3k_phi.enc_app, enc1. change (enc6 [2; 0; 0]) with [Tp; T1; T0; T0].
    rewrite !app_assoc, E3. reflexivity.
Qed.
