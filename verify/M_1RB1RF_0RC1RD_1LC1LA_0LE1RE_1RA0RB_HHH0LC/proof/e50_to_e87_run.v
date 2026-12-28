(* 13 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_d1_level2 b2_to_s3_walk c1_to_s8_bor d18_to_d26_hand e0_to_e0_fastphi e12_to_e12_place e15_to_e17_bval e17_to_e54_endl
 e1b_to_e1b_sim8 e22_to_e57_ev e4_to_s17_fast e50_to_e54_e3end e9_to_e16_pi m3_to_s6_dd r2_to_r6_sym r3_junc_to_junc r_to_t_count s_frame_to_shed.
From L3 Require lin3e35_kap lin3e93_sweep.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e116_abs.
Import lin3e51_sweepv lin3e82_word lin3e93_sweep lin3e12_place lin3e17_val.
Local Open Scope Z_scope.
Fixpoint trv (p : nat) (I : Z) : Z := match p with O => I | S p' => trv p' (4 * I + 6 - 2 * 4 ^ Z.of_nat (S p')) end.
Lemma trv_closed p : forall I, 15 * trv p I = 15 * 4 ^ Z.of_nat p * I + 30 * 4 ^ Z.of_nat p - 8 * 16 ^ Z.of_nat p - 22.
Proof.
  induction p as [|p IH]; intro I; [cbn; lia|]. cbn [trv]. rewrite IH.
  rewrite !Nat2Z.inj_succ, !Z.pow_succ_r by lia.
  assert (E : 16 ^ Z.of_nat p = 4 ^ Z.of_nat p * 4 ^ Z.of_nat p).
  { change 16 with (4 * 4). rewrite Z.pow_mul_l. reflexivity. }
  rewrite E. generalize (4 ^ Z.of_nat p). intro a. ring.
Qed.
Lemma dtsN_S p : dtsN (S p) = (6 * lin3e0_fastphi.LpF p)%N :: dtsN p.
Proof. reflexivity. Qed.
Lemma sixLz p : Z.of_N (6 * lin3e0_fastphi.LpF p) = 2 * 4 ^ Z.of_nat (S p) - 2.
Proof.
  rewrite lin3e0_fastphi.LpF_eq. pose proof (lin3e12_place.sixL p) as E. apply (f_equal Z.of_N) in E.
  rewrite N2Z.inj_add, !N2Z.inj_mul, N2Z.inj_pow, nat_N_Z in E. change (Z.of_N 2) with 2 in E. change (Z.of_N 4) with 4 in E. lia.
Qed.
Lemma bres2 (Iv : Z) : (- Iv) mod 4 = 2 -> bres Iv = 2%nat.
Proof. intro H. unfold bres. rewrite H. reflexivity. Qed.
Lemma bres_step (Iv : Z) p : (- (4 * Iv + 4 - (2 * 4 ^ Z.of_nat (S p) - 2))) mod 4 = 2.
Proof.
  rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia.
  replace (- (4 * Iv + 4 - (2 * (4 * 4 ^ Z.of_nat p) - 2))) with (2 + (2 * 4 ^ Z.of_nat p - Iv - 2) * 4) by ring.
  rewrite Z_mod_plus_full. reflexivity.
Qed.
Lemma bres_trv p I : bres (trv (S p) I) = 2%nat.
Proof.
  revert I. induction p as [|p IH]; intro I.
  - cbn [trv]. apply bres2. change (4 ^ Z.of_nat 1) with 4.
    replace (- (4 * I + 6 - 2 * 4)) with (2 + (- I) * 4) by ring. rewrite Z_mod_plus_full. reflexivity.
  - change (trv (S (S p)) I) with (trv (S p) (4 * I + 6 - 2 * 4 ^ Z.of_nat (S (S p)))). apply IH.
Qed.
(* The last landing pays for every earlier one. A regular marker leaves
   residue two, and its landing value is
      L' = 4*L + 6 - gap - 4*b,    b = (-Iv) mod 4.
   The gap is at least six. Even the extra height required at KE, b=3
   follows from L' >= 0 once the gap covers the contact. *)
Definition ordinary k q Iv p :=
  (k=KE /\ ((bres Iv < 3)%nat \/ 16*Z.of_nat q+24 <= 2*4^Z.of_nat p-2)) \/
  (k=K1 /\ Nat.even (bres Iv)=true).
Lemma train_back k Hd p : forall q Iv,
  ordinary k q Iv p -> 0 <= lval Hd (p+q) (trv p Iv) ->
  0 <= lval Hd q Iv /\
  vtrain (k,Hd,q,Iv) (dtsN p) = Some (k,Hd,(p+q)%nat,trv p Iv).
Proof.
  induction p as [|p IH]; intros q Iv H Last.
  - exact (conj Last eq_refl).
  - set (J:=4*Iv+6-2*4^Z.of_nat (S p)).
    assert (R:bres J=2%nat).
    { unfold J. replace (4*Iv+6-2*4^Z.of_nat (S p)) with
        (4*Iv+4-(2*4^Z.of_nat (S p)-2)) by ring.
      apply bres2, bres_step. }
    assert (T:ordinary k (S q) J p).
    { unfold ordinary. rewrite R. destruct H as [[-> _]|[-> _]];auto with arith. }
    replace (S p + q)%nat with (p+S q)%nat in Last |- * by lia.
    destruct (IH _ _ T Last) as [L Run].
    assert (A:lval Hd (S q) J =
      4*lval Hd q Iv+8-2*4^Z.of_nat (S p)-4*Z.of_nat (bres Iv)).
    { unfold lval. rewrite R, !p4_eq, (Nat2Z.inj_succ (S q)), Z.pow_succ_r by lia.
      unfold J. change (Z.of_nat 2) with 2. ring. }
    assert (D:4<=4^Z.of_nat (S p)).
    { rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia.
      pose proof (Z.pow_pos_nonneg 4 (Z.of_nat p) ltac:(lia) ltac:(lia)). lia. }
    split;[lia|]. rewrite dtsN_S. cbn [vtrain].
    enough (E:vmk (k,Hd,q,Iv) (6*lin3e0_fastphi.LpF p) = Some (k,Hd,S q,J))
      by (rewrite E;exact Run).
    unfold vmk. rewrite sixLz. unfold J.
    replace (4*Iv+6-2*4^Z.of_nat (S p)) with (4*Iv+4-(2*4^Z.of_nat (S p)-2)) by ring.
    destruct (bres_spec Iv) as (_ & _ & B).
    destruct H as [[-> G]|[-> G]]; destruct (bres Iv) as [|[|[|[|b]]]];
      try discriminate;try lia;
      repeat match goal with |- context[(?a <=? ?b)%Z] =>
        rewrite (proj2 (Z.leb_le a b) ltac:(lia)) end;reflexivity.
Qed.
(* A desired final credit n translates to one inequality at the entrance.
   The formula is 15*(T+2) = 4^p * (15*(I+2) - 8*4^p) + 8. *)
Lemma trv_credit p I n :
  0<=n -> 8*p4 p + 15*n <= 15*(I+2) -> n <= trv p I + 2.
Proof.
  rewrite p4_eq. intros N D. pose proof (trv_closed p I) as T.
  replace (16^Z.of_nat p) with (4^Z.of_nat p * 4^Z.of_nat p) in T
    by (rewrite <-Z.pow_mul_l;reflexivity).
  pose proof (Z.pow_pos_nonneg 4 (Z.of_nat p) ltac:(lia) ltac:(lia)).
  nia.
Qed.
Lemma train_ends k Hd q p I :
  ordinary k q I p -> 0 <= trv p I ->
  vtrain (k,Hd,q,I) (dtsN p) = Some (k,Hd,(p+q)%nat,trv p I).
Proof.
  intros H L. refine (proj2 (train_back k Hd p q I H _)).
  unfold lval,hv. pose proof (Z.pow_pos_nonneg 4 (Z.of_nat (S (p+q))) ltac:(lia) ltac:(lia)).
  rewrite p4_eq. destruct Hd as [|h [|x u]];nia.
Qed.
Definition I1of (Iv : Z) (p : nat) : Z := 4*Iv + 6 - 2*4^Z.of_nat (S (S p)).
Lemma first_two I p : bres (I1of I p)=2%nat.
Proof.
  unfold I1of. replace (4*I+6-2*4^Z.of_nat (S (S p))) with
    (4*I+4-(2*4^Z.of_nat (S (S p))-2)) by ring.
  apply bres2,bres_step.
Qed.
Lemma absorb_T q Iv I p (g:N) :
  vmk (K1,[0%nat],q,Iv) (6*lin3e0_fastphi.LpF (S p)) =
      Some (K1,[0%nat],S q,I1of I p) ->
  8*p4 (S p) + 15*(Z.of_nat (S p + S q)+8) <= 15*(I1of I p+2) ->
  32*Z.of_nat (S p+S q) + 72 <= Z.of_N g ->
  vobj (K1,[0%nat],q,Iv) (OT (dtsN (S (S p))) g) =
    Some (KV,[0%nat],(3+(S p+S q))%nat,64*trv (S p) (I1of I p)+152-Z.of_N g).
Proof.
  intros E H G. cbn [vobj]. rewrite dtsN_S. cbn [vtrain]. rewrite E.
  pose proof (trv_credit (S p) (I1of I p) (Z.of_nat (S p+S q)+8) ltac:(lia) H) as T.
  assert (A:ordinary K1 (S q) (I1of I p) (S p)).
  { right. split;[reflexivity|rewrite first_two;reflexivity]. }
  rewrite (train_ends _ [0%nat] _ _ _ A ltac:(lia)).
  unfold vend,lval. rewrite bres_trv. cbn [hv Nat.even].
  repeat match goal with |- context[(?a <=? ?b)%Z] =>
    rewrite (proj2 (Z.leb_le a b) ltac:(lia)) end;reflexivity.
Qed.
End lin3e116_abs.

Module lin3e52_odd.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3s3_vdesc lin3d24_leftend lin3d38_level0 lin3e23_body lin3e50_sweep.
Lemma c_deathV : forall l r,
  l <* <[1;1;0;0] {{C}}> [1;0; 0;0;1;1;1;1;1;1;1;1;1;1;1] *> [0]^^36 *> r -[tm]->*
  l {{C}}> [1;0] *> [0]^^31 *> [1;1;1;1;1;1; 0;0;0;0;0;0;1;1;1; 0;1;1;1; 1;1;1] *> r.
Proof. intros l r. cbn [lpow]. es' & l r. Qed.
Definition WdV : list rt := repeat Tp 31 ++ [T0; T0] ++ repeat Tp 5 ++ [T1; T1; T0].
Lemma deathV l0 r : cfgR l0 2 XVfin (tc TVfin *> [S0]^^36 *> r) -[tm]->* lin3w_wipe.CHr l0 [] WdV r.
Proof. exact (c_deathV l0 r). Qed.
Local Open Scope N_scope.
Definition tok (s n : N) : N := 6 + 3 * s + n.
Lemma tok_nat s n : N.to_nat (tok s n) = (6 + 3 * N.to_nat s + N.to_nat n)%nat.
Proof. unfold tok. lia. Qed.
Definition freeO (st : rst) (K : list N) : option (nat * N) :=
  match st with
  | (FVO P, s, n) =>
    if (Nat.leb 2 P && (1 <=? s) && (s <=? 2 * lin3e0_fastphi.LpF P) && forallb (N.leb 2) K)%bool
    then Some (P, tok s n) else None
  | _ => None
  end.
Definition toksO (P : nat) (m0 : N) (K : list N) : list nat := map N.to_nat (vKN 1 (P - 2)) ++ [2%nat; N.to_nat m0] ++ map N.to_nat K.
Lemma forallb_le2 K : forallb (N.leb 2) K = true -> Forall (le 2) (map N.to_nat K).
Proof.
  induction K as [|t K IH]; intro H; [constructor|]. cbn [forallb] in H. apply andb_prop in H as [H1 H2].
  apply N.leb_le in H1. cbn [map]. constructor; [lia|exact (IH H2)].
Qed.
Lemma walk_out (A B : list nat) W : Forall (le 2) (A ++ B) -> lin3w_wipe.startsPO' W = true ->
  lin3w_wipe.CHr (ls 0inf (B ++ KA)) A W 0inf -[tm]->+ Barr0 (retS (A ++ B) (rs (tl0 W) 0inf)).
Proof.
  intros H1 H2. unfold lin3w_wipe.CHr. rewrite <- lin3s3_vdesc.ls_app4, app_assoc.
  exact (ret_run (A ++ B) W 0inf H1 H2).
Qed.
Lemma tailO (TK : list nat) (m : nat) (KK : list nat) : Forall (le 2) TK -> (2 <= m)%nat -> Forall (le 2) KK ->
  cfgR (ls (ls 0inf (KK ++ KA)) (TK ++ [2%nat; m])) 2 XVfin (tc TVfin *> 0inf) -[tm]->+
  Barr0 (retS (TK ++ [2%nat; m] ++ KK) (rs (tl0 WdV) 0inf)).
Proof.
  intros H1 H2 H3.
  replace (tc TVfin *> 0inf) with (tc TVfin *> [S0]^^36 *> 0inf) by (rewrite lin3b2_rle.zeros_inf; reflexivity).
  eapply evstep_progress_trans; [apply deathV|].
  rewrite <- lin3s3_vdesc.ls_app4, app_assoc.
  replace (TK ++ [2%nat; m] ++ KK) with ([] ++ (TK ++ [2%nat; m]) ++ KK) by (cbn [app]; rewrite <- app_assoc; reflexivity).
  apply walk_out; [|reflexivity].
  cbn [app]. rewrite <- app_assoc. apply Forall_app. split; [exact H1|]. constructor; [lia|]. constructor; [exact H2|exact H3].
Qed.
Theorem freeO_ok st K P m0 : freeO st K = Some (P, m0) ->
  rden st (ls 0inf (map N.to_nat K ++ KA)) 0inf -[tm]->+
  Barr0 (retS (toksO P m0 K) (rs (tl0 WdV) 0inf)).
Proof.
  destruct st as [[Fm s] n]. destruct Fm as [q T|q T|q|q]; cbn [freeO]; try discriminate.
  destruct (Nat.leb 2 q && (1 <=? s) && (s <=? 2 * lin3e0_fastphi.LpF q) && forallb (N.leb 2) K)%bool eqn:EC; [|discriminate].
  apply andb_prop in EC as [EC E4]. apply andb_prop in EC as [EC E3]. apply andb_prop in EC as [E1 E2].
  apply Nat.leb_le in E1. apply N.leb_le in E2, E3. rewrite lin3e0_fastphi.LpF_eq, LpN_eq in E3.
  intro H. injection H as <- <-.
  unfold rden. rewrite <- (N2Nat.id s) at 1 2. rewrite phiFN_eq. cbn [phiF].
  set (l0 := ls 0inf (map N.to_nat K ++ KA)).
  assert (EP : q = S (1 + (q - 2))) by lia.
  assert (Hs : (N.to_nat s <= 2 * Lp (S (1 + (q - 2))))%nat) by (rewrite <- EP; lia).
  destruct (vdesc (q - 2) 1 (N.to_nat s) l0 (N.to_nat n) (le_n 1) Hs) as (t & Ht & Hrun).
  rewrite <- EP in Hrun. unfold XV, TV in Hrun.
  destruct t as [|t]; [lia|]. apply multistep_progress in Hrun.
  eapply progress_trans; [exact Hrun|].
  fold (XV 1 (2 * Lp 1 - 2)) (TV 1 (2 * Lp 1 - 2)).
  pose proof XVfin_eq as EX. pose proof TVfin_eq as ET. unfold vfin in EX, ET. rewrite EX, ET.
  unfold toksO, l0.
  rewrite <- tok_nat.
  apply tailO; [apply lin3s14_ltape.toksN_ge2|rewrite tok_nat; lia|apply forallb_le2; exact E4].
Qed.
End lin3e52_odd.

Module lin3e52_even.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3s3_fdesc lin3d24_leftend lin3d38_level0 lin3e23_body lin3e51_blife.
Definition fzVw (P : nat) : list rt := enc (dg (removelast (blk P (Lp P - 1))) ++ [phi_ (last (blk P (Lp P - 1)) pA)]).
Definition fzV (P : nat) (r : side) : side := [1;1;1;1;1;1;1] *> rs (fzVw P) (tc (vtail (blk P (Lp P - 1))) *> r).
Definition fwK (Kp : list nat) : list rt := fold_left (fun W t => wstep t W) Kp [Tp].
Lemma tl0_app W X : W <> [] -> tl0 (W ++ X) = tl0 W ++ X.
Proof. destruct W as [|[] W]; [congruence| | |]; intros _; reflexivity. Qed.
Lemma fw_tail K : forall W X, W <> [] ->
  fold_left (fun W t => wstep t W) K (W ++ X) = fold_left (fun W t => wstep t W) K W ++ X.
Proof.
  induction K as [|t K IH]; intros W X HW; [reflexivity|]. cbn [fold_left].
  assert (E : wstep t (W ++ X) = wstep t W ++ X).
  { unfold wstep. rewrite tl0_app by exact HW. rewrite <- app_assoc. reflexivity. }
  rewrite E. apply IH. unfold wstep. destruct (repeat Tp (t - 2)); discriminate.
Qed.
Lemma lwin_T1 : lin3r3_win.lwin [S0;S1;S1;S1] 2 = Some ([S1;S1;S1], 16%N).
Proof. vm_compute. reflexivity. Qed.
Lemma last_round U l0 n r : Forall (fun x => x <= 1) U ->
  cfgR l0 n (enc (2%nat :: U ++ [1%nat])) ([S0;S0] *> r) -[tm]->* cfgR l0 (3 + n) (enc (2%nat :: U ++ [0%nat])) r.
Proof.
  intro HU.
  destruct (lin3r3_win.win_round U _ _ _ _ l0 n r HU lwin_T1) as (t & _ & Ht).
  change (2%nat :: U ++ [1%nat]) with ((2%nat :: U) ++ [1%nat]). change (2%nat :: U ++ [0%nat]) with ((2%nat :: U) ++ [0%nat]).
  rewrite !enc_app. unfold cfgR, CHr in *. rewrite !rs_app.
  apply multistep_evstep_iff. exists t. exact Ht.
Qed.
Lemma dstk_ge2 q : Forall (le 2) (dstk q).
Proof.
  induction q as [|q IH]; cbn [dstk]; [repeat constructor; lia|].
  apply Forall_app. split; [exact IH|]. constructor; [lia|]. constructor; [unfold lin3r6_desc.gtok; lia|constructor].
Qed.
Lemma parent_life q s n l0 G g r : 2 <= q -> s <= 2 * Lp q ->
  G + clO q s = 3 * s + 21 + 8 * Lp (q - 1) + 4 * (q - 1) + g ->
  cfgR l0 n (enc (phiO q s)) (tc tE *> [S0]^^G *> r) -[tm]->*
  lin3s_frame.CHr (ls l0 [2; 6 + 3 * s + n]) (dstk (q - 1)) [T1] ([S1] *> [S0]^^g *> r).
Proof.
  intros Hq Hs HG.
  set (p := q - 1) in *. assert (Hp : 1 <= p) by lia.
  pose proof (Lp_pos p) as HLp. pose proof (Lp_pos q) as HLq.
  destruct (conjO p (2 * Lp p - 1) tE (or_introl eq_refl) ltac:(lia)) as [c Hc].
  replace (2 * Lp p - 1 - 1) with (2 * Lp p - 2) in Hc by lia.
  pose proof (level_cost q c Hq) as LC. fold p in LC. specialize (LC Hc).
  assert (HF : famOK (FO q tE)) by (left; reflexivity).
  pose proof (usedF_eq (FO q tE) s s HF ltac:(cbn [maxS]; lia) (le_n _)) as U1.
  pose proof (usedF_eq (FO q tE) (2 * Lp q - 2) (2 * Lp q - 2) HF ltac:(cbn [maxS]; lia) (le_n _)) as U2.
  rewrite Nat.sub_diag in U1, U2. unfold cellsF, encF in U1, U2. cbn [phiF fst snd tlen tc length] in U1, U2.
  fold (clO q s) in U1. fold (clO q (2 * Lp q - 2)) in U2.
  pose proof (clO_le p (2 * Lp p - 2)) as BD. pose proof (Lp_ge p) as HGp.
  set (b := usedF (FO q tE) s s + usedEnd (FO q tE) + c) in *.
  set (D := 8 * Lp p + 4 * p + 9 - clO p (2 * Lp p - 2)).
  destruct (fstep q tE s n G l0 r _ _ c (or_introl eq_refl) Hq Hs Hc ltac:(fold b; lia)) as (_ & _ & R1).
  fold b in R1. fold p in R1.
  eapply evstep_trans; [exact R1|].
  replace (G - b) with (D + g) by lia.
  exact (Bdesc p Hp (ls l0 [2; 6 + 3 * s + n]) D g r ltac:(unfold D; lia)).
Qed.
Lemma walk_outX (A B : list nat) W X : Forall (le 2) (A ++ B) -> lin3w_wipe.startsPO' W = true ->
  lin3w_wipe.CHr (ls 0inf (B ++ KA)) A W X -[tm]->+ Barr0 (retS (A ++ B) (rs (tl0 W) X)).
Proof.
  intros H1 H2. unfold lin3w_wipe.CHr. rewrite <- lin3s3_vdesc.ls_app4, app_assoc.
  exact (ret_run (A ++ B) W X H1 H2).
Qed.
Local Open Scope N_scope.
End lin3e52_even.

Module lin3e53_link.
Import lin3r_round lin3b1_jump lin3e23_body lin3e25_body lin3e52_odd.
Local Open Scope N_scope.
Definition FtrO (P : nat) : side :=
  [S1;S1;S1] *> ([S0]^^0 *> [S1;S1;S1] *> retS (map N.to_nat (lin3s3_vdesc.vKN 1 (P - 2))) (rs (tl0 WdV) 0inf)).
Lemma Fin_retS K : forall v, Fin v -> Fin (retS K v).
Proof.
  induction K as [|t K IH]; intros v Hv; [exact Hv|]. cbn [retS]. apply IH.
  apply Fin_pow. apply (Fin_app [S1;S1;S1]). exact Hv.
Qed.
Lemma Fin_rs W : Fin (rs W 0inf).
Proof. rewrite rs_flat. apply Fin_app. exact (Fin_den []). Qed.
Lemma toksO_split P m0 K : 2 <= m0 ->
  retS (toksO P m0 K) (rs (tl0 WdV) 0inf) = retS (map N.to_nat K) ([S0]^^(N.to_nat (m0 - 2)) *> FtrO P).
Proof.
  intro Hm. unfold toksO, FtrO. rewrite !retS_app. cbn [retS].
  replace (N.to_nat m0 - 2)%nat with (N.to_nat (m0 - 2)) by lia. reflexivity.
Qed.
End lin3e53_link.

Module lin3e53_q3.
Import lin3b1_jump lin3e25_body lin3e52_even.
Local Open Scope N_scope.
Lemma Fin_fzV P : Fin (fzV P 0inf).
Proof.
  unfold fzV. apply (Fin_app [S1;S1;S1;S1;S1;S1;S1]). rewrite rs_flat. apply Fin_app. apply Fin_app. exact (Fin_den []).
Qed.
End lin3e53_q3.

Module lin3e208_marker.
Import lin3e82_word lin3e93_sweep lin3e17_val lin3e116_abs.
Local Open Scope Z_scope.
Definition shift0 (I:Z) := I + (if Nat.even (bres I) then 0 else 6).
Lemma all_first q I p :
  12 * Z.of_nat q + 6 <= I -> I + 11 <= p4 (S q) ->
  48 * Z.of_nat q + 40 <= 2 * 4 ^ Z.of_nat (S (S p)) - 2 ->
  vmk (K1,[0%nat],q,I) (6 * lin3e0_fastphi.LpF (S p)) =
   Some (K1,[0%nat],S q,I1of (shift0 I) p).
Proof.
 intros A B C. unfold vmk,lval,shift0,I1of. cbn [hv]. rewrite sixLz.
 destruct (bres_spec I) as (d & D & H).
 destruct (bres I) as [|[|[|[|t]]]]; [| | | |lia];
 cbn [Nat.even];
 repeat match goal with |- context[(?a <=? ?b)%Z] => rewrite (proj2 (Z.leb_le a b) ltac:(lia)) end;
 cbn [andb]; f_equal; f_equal; lia.
Qed.
(* One odd contact adds 24 after scaling, so move the initial value
   by six. The remaining markers then see ordinary input. *)
Theorem shifted_train q I p :
 12*Z.of_nat q+6 <= I -> I+11 <= p4 (S q) ->
 48*Z.of_nat q+40 <= 2*p4 (S (S p))-2 ->
 0 <= trv (S (S p)) (shift0 I) ->
 vtrain (K1,[0%nat],q,I) (dtsN (S (S p))) =
   Some (K1,[0%nat],(S (S p)+q)%nat,trv (S (S p)) (shift0 I)).
Proof.
 intros L U G T. rewrite p4_eq in G.
 rewrite dtsN_S. cbn [vtrain]. rewrite (all_first _ _ p L U G).
 replace (S (S p)+q)%nat with (S p+S q)%nat by lia.
 apply (train_ends K1 [0%nat] (S q) (S p) (I1of (shift0 I) p));[|exact T].
 right. split;[reflexivity|]. rewrite first_two. reflexivity.
Qed.
End lin3e208_marker.

Module lin3e106_kc.
Import lin3t_round lin3k_phi lin3b1_jump lin3s7_blk lin3e58_eb lin3e35_kap lin3r20_round.
Local Open Scope Z_scope.
Lemma cOvn_gen n : Z.of_nat (lin3e58_eb.cOvn (S n)) + Z.of_N (kapG 1 n) = 2 + Z.of_N (kapG 1 (S n)).
Proof.
  pose proof (lin3e58_eb.cOvn_spec (S n)) as HO. apply roundT_cells in HO. rewrite !rl_enc in HO.
  unfold phiE in HO. cbn [dsum length tlen tc] in HO. rewrite !dsum_app, !length_app, !len_dg in HO. cbn [dsum length] in HO.
  pose proof (blkN_eq (S n) 0) as B0. pose proof (blkN_eq (S n) (Lp (S n) - 1)) as B1.
  pose proof (LpN_eq (S n)) as EL.
  replace (N.of_nat (Lp (S n) - 1)) with (LpN (S n) - 1)%N in B1 by lia. change (N.of_nat 0) with 0%N in B0.
  rewrite <- B0, <- B1 in HO. rewrite !blkN_length in HO.
  pose proof (dsum_dg (blkN (S n) 0)) as D0. pose proof (dsum_dg (blkN (S n) (LpN (S n) - 1))) as D1.
  unfold kapG. set (w1 := blkN (S n) (LpN (S n) - 1)) in *.
  cbn [blkN N.eqb] in D0. cbv zeta in D0. cbn [lin3s7_blk.cellsW lin3s7_blk.ccl] in D0.
  cbn [blkN N.eqb] in HO. cbv zeta in HO. lia.
Qed.
Section KapQ.
Variable ka : nat.
Hypothesis Hk : (3 <= ka)%nat.
Let k := (ka - 1)%nat.
Let P0 := P0K ka.
Let q := (2 * P0 + 5)%nat.
Local Open Scope N_scope.
Theorem kap2_P0 : kapG 2 P0 = N.of_nat P0.
Proof using Hk.
  rewrite (kapB_fam k 2 P0 1) by (unfold P0, P0K, lK; fold k; lia).
  rewrite tail1 by (unfold k; lia). unfold P0, P0K, lK. fold k. pose proof (LpN_lin k). lia.
Qed.
Theorem kap2_q : kapG 2 q = N.of_nat q.
Proof using Hk.
  rewrite (kapP_fam k 2 q 0) by (unfold q, P0, P0K, lK; fold k; lia).
  rewrite tail0. unfold q, P0, P0K, lK. fold k. pose proof (LpN_lin k). lia.
Qed.
Theorem kap1_q : kapG 1 q = N.of_nat q - 1.
Proof using Hk.
  rewrite (kapP_fam k 1 q 1) by (unfold q, P0, P0K, lK; fold k; lia).
  rewrite tail1 by (unfold k; lia). unfold q, P0, P0K, lK. fold k. pose proof (LpN_lin k). lia.
Qed.
Theorem kap1_Sq : kapG 1 (S q) = N.of_nat q + 1.
Proof using Hk.
  rewrite (kapP_fam k 1 (S q) 0) by (unfold q, P0, P0K, lK; fold k; lia).
  rewrite tail0. unfold q, P0, P0K, lK. fold k. pose proof (LpN_lin k). lia.
Qed.
Theorem gB_Sq0 : gB (S q) 0 = N.of_nat q + 1.
Proof using Hk.
  unfold gB. rewrite blkS_0. cbn [lin3s7_blk.cellsW lin3s7_blk.ccl]. pose proof kap1_q as E. unfold kapG in E. rewrite E.
  unfold q, P0, P0K. lia.
Qed.
Theorem cOvN_Sq : lin3e58_eb.cOvN (S q) = 4.
Proof using Hk.
  rewrite lin3e58_eb.cOvN_eq. pose proof (cOvn_gen q) as E. rewrite kap1_q, kap1_Sq in E.
  assert (1 <= N.of_nat q) by (unfold q; lia). lia.
Qed.
End KapQ.
End lin3e106_kc.

Module lin3h84_ice.
Import lin3r_rules lin3r_round lin3k_phi lin3c3_marker lin3d25_train.
Local Open Scope nat_scope.
Definition iceFar (q:nat) : side := trainR (lin3e51_wake.dts q) (lin3e50_btrain.Db *> const s0).
Lemma ice_walk X B w T :
 2<=X -> Forall (le 2) B ->
 ls (ls 0inf (B++lin3d24_leftend.KA)) [2;X] {{C}}> [S1;S0] *> [S0] *> [S0]^^w *> T -[tm]->+
 lin3d38_level0.Barr0 (lin3e23_body.retS B ([S0]^^(X-2) *> mk6 *> [S0]^^w *> T)).
Proof.
 intros HX HB.
 pose proof (lin3e52_even.walk_outX [2;X] B (repeat Tp (S w)) T
   ltac:(constructor;[lia|constructor;[lia|exact HB]]) eq_refl) as Wk.
 unfold lin3w_wipe.CHr in Wk. rewrite lin3w_episodes.rs_rep_nil in Wk.
 rewrite lin3e23_body.retS_app in Wk. cbn [lin3e23_body.retS repeat tl0] in Wk.
 rewrite lin3w_episodes.rs_rep_nil in Wk. exact Wk.
Qed.
Lemma Fin_train l : forall v, lin3e25_body.Fin v -> lin3e25_body.Fin (trainR l v).
Proof.
 induction l as [|h l IH];intros v F;[exact F|].
 cbn [trainR]. apply lin3e25_body.Fin_app. apply lin3e25_body.Fin_pow. exact (IH v F).
Qed.
Lemma ice_end q : exists X,lin3e25_body.Fin X /\ iceFar (S q)=mk6 *> X.
Proof.
 exists ([S0]^^(6*Lp q) *> trainR (lin3e51_wake.dts q) (lin3e50_btrain.Db *> const s0)).
 split;[|reflexivity]. apply lin3e25_body.Fin_pow. apply Fin_train.
 apply lin3e25_body.Fin_app. exact (lin3e25_body.Fin_den []).
Qed.
End lin3h84_ice.

Module lin3s11_chain.
Import lin3r_rules lin3t_round lin3k_phi lin3b1_jump lin3b2_rle lin3s7_child lin3s8_bor lin3s8_chain lin3s11_tape lin3s11_frame.
Definition len4 (R : list run) : bool := match R with _ :: _ :: _ :: _ :: _ => true | _ => false end.
Lemma chF_app P f R inc f2 R2 X : len4 R = true -> chF P f R = Some (inc, f2, R2) -> chF P f (R ++ X) = Some (inc, f2, R2 ++ X).
Proof.
  destruct f as [[[[LP xm] rho] Dv] b]. unfold chF.
  destruct R as [|[[] G] [|[[] m] [|[[] h] [|r R']]]]; cbn [len4]; try discriminate.
  intros _. cbn [app]. destruct ((m =? 6)%N && (8 <? h)%N)%bool; [|discriminate].
  destruct (fastStep8 P rho Dv b G) as [[[k1 rho2] D2]|]; [|discriminate].
  intro H. injection H as <- <- <-. f_equal. f_equal. rewrite <- (pushn_app _ _ (r :: R') X) by congruence. reflexivity.
Qed.
Lemma chO_app F f R inc F2 s2 f2 R2 X : len4 R = true -> chO F f R = Some (inc, F2, s2, f2, R2) ->
  chO F f (R ++ X) = Some (inc, F2, s2, f2, R2 ++ X).
Proof.
  intro HL. destruct F as [P []|P []|P|P]; destruct f as [f0|]; cbn [chO]; try discriminate.
  - destruct (chF P f0 R) as [[[i3 f3] R3]|] eqn:E; [|discriminate].
    rewrite (chF_app _ _ _ _ _ _ X HL E). destruct f3 as [[[[a b] c] d] e]. intro H. injection H as <- <- <- <- <-. reflexivity.
  - destruct (chF P f0 R) as [[[i3 f3] R3]|] eqn:E; [|discriminate].
    rewrite (chF_app _ _ _ _ _ _ X HL E). destruct f3 as [[[[a b] c] d] e]. intro H. injection H as <- <- <- <- <-. reflexivity.
Qed.
Definition sst : Type := (fam * N * option fstate * N * list run * list titem * nat)%type.
Definition runR (l0 : side) (F : fam) (s n : N) (R : list run) (Z : list titem) :=
  cfgR l0 (N.to_nat n) (enc (fst (phiFN F s))) (tc (snd (phiFN F s)) *> den (R ++ matI Z) 0inf).
End lin3s11_chain.

Module lin3e105_tw.
Import lin3k_phi lin3b1_jump lin3e15_psi lin3e17_any lin3e50_sweep lin3e82_word lin3e93_sweep.
Definition sOf (h : nat) (P : nat) (Z : list ps) : N := if (h =? 1)%nat then (idx Z + 1)%N else (idx Z + LpN P + 1)%N.
Lemma endV h Z P l n r : okG Z -> length Z = P -> (h <= 1)%nat ->
  cfgK KV [h] Z l n r = rden (FVO P, sOf h P Z, N.of_nat n) l r.
Proof.
  intros HZ HL Hh. destruct (okG_blk Z HZ) as (_ & Hlt & HB). rewrite HL in Hlt, HB.
  unfold cfgK, rden, sOf. cbn [isV rin tin kT phiFN]. unfold phiVON, phiVO_hwN. rewrite Nat2N.id.
  destruct h as [|[|h]]; [| |lia]; cbn [Nat.eqb].
  - replace (idx Z + LpN P + 1 =? 0)%N with false by (symmetry; apply N.eqb_neq; lia).
    replace (idx Z + LpN P + 1 <=? LpN P)%N with false by (symmetry; apply N.leb_gt; lia).
    cbn [fst snd]. rewrite blkFast_eq. replace (idx Z + LpN P + 1 - LpN P - 1)%N with (idx Z) by lia. rewrite HB. reflexivity.
  - replace (idx Z + 1 =? 0)%N with false by (symmetry; apply N.eqb_neq; lia).
    replace (idx Z + 1 <=? LpN P)%N with true by (symmetry; apply N.leb_le; lia).
    cbn [fst snd]. rewrite blkFast_eq. replace (idx Z + 1 - 1)%N with (idx Z) by lia. rewrite HB. reflexivity.
Qed.
Lemma LpN3 P : (3 * Z.of_N (LpN P) + 1 = 4 ^ Z.of_nat (S P))%Z.
Proof.
  induction P as [|P IH]; [reflexivity|]. cbn [LpN].
  replace (Z.of_nat (S (S P))) with (Z.succ (Z.of_nat (S P))) by lia. rewrite Z.pow_succ_r by lia. lia.
Qed.
Lemma sOf_lb h Z P : okG Z -> length Z = P -> (h <= 1)%nat ->
  (Eh [h] Z + 4 ^ Z.of_nat (S P) - 1 <= 3 * Z.of_N (sOf h P Z))%Z /\ (sOf h P Z <= 2 * LpN P)%N.
Proof.
  intros HZ HL Hh. destruct (okG_blk Z HZ) as (Hf & Hlt & _). rewrite HL in Hlt.
  pose proof (idx3 Z Hf) as E3. rewrite Ew_Ev, HL in E3. pose proof (LpN3 P) as L3.
  unfold Eh, sOf, hv. rewrite HL. destruct h as [|[|h]]; [| |lia]; cbn [Nat.eqb]; split; lia.
Qed.
End lin3e105_tw.

Module lin3e87_free.
Import lin3r_rules lin3b1_jump lin3e50_sweep.
Local Open Scope N_scope.
Theorem free_rounds F s n k l : famOK F -> s <= maxSN F -> 1 <= k -> k <= s ->
  rden (F, s, n) l 0inf -[tm]->+ rden (F, s - k, n + 3 * k) l 0inf.
Proof.
  intros HF Hs Hk1 Hk.
  destruct (phi_jump_N F s k (usedFN F s k) l (N.to_nat n) 0inf HF Hs Hk (N.le_refl _)) as (t & Ht & R).
  rewrite N.sub_diag in R. change (N.to_nat 0) with 0%nat in R. cbn [lpow Str_app] in R.
  rewrite lin3b2_rle.zeros_inf in R.
  unfold rden. replace (N.to_nat (n + 3 * k)) with (3 * N.to_nat k + N.to_nat n)%nat by lia.
  destruct t as [|t]; [lia|]. exact (multistep_progress _ _ _ _ R).
Qed.
Theorem free_to F s n s0 n0 l : famOK F -> s <= maxSN F -> s0 < s -> 3 * s + n = 3 * s0 + n0 ->
  rden (F, s, n) l 0inf -[tm]->+ rden (F, s0, n0) l 0inf.
Proof.
  intros HF Hs H0 E.
  pose proof (free_rounds F s n (s - s0) l HF Hs ltac:(lia) ltac:(lia)) as R.
  replace (s - (s - s0)) with s0 in R by lia. replace (n + 3 * (s - s0)) with n0 in R by lia. exact R.
Qed.
End lin3e87_free.

Module lin3e50_link.
Import lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3b2_rle lin3b2_sim lin3s11_tape lin3s14_ltape lin3e50_sweep.
Local Open Scope N_scope.
Lemma left_split_gen LL n L0 l : left_split LL = Some (n, L0) -> den LL l = base (den L0 l) (N.to_nat n).
Proof.
  unfold left_split, base. destruct LL as [|[[] a] rest]; try discriminate.
  destruct (N.eqb_spec a 2) as [Ha|Ha].
  - subst a. destruct rest as [|[[] k] L0'];
      intro H; injection H as <- <-; reflexivity.
  - destruct (N.ltb_spec 2 a) as [Hb|Hb]; [|discriminate]. intro H. apply Some_pair_inj in H. destruct H as [<- <-]. cbn [den].
    replace (N.to_nat a) with (2 + N.to_nat (a - 2))%nat by lia. rewrite lpow_add, Str_app_assoc. reflexivity.
Qed.
Lemma reg_in LL RR Z ZL n L0 Fm s R' : left_split LL = Some (n, L0) ->
  strip (rle_cells (S0 :: flat (enc (fst (phiFN Fm s))) ++ tc (snd (phiFN Fm s)))) RR = Some R' ->
  sdenL (((C, LL, S1, RR), Z), ZL) = rden (Fm, s, n) (den L0 (den (matL ZL) 0inf)) (den R' (den (matI Z) 0inf)).
Proof.
  intros H1 H2. apply strip_spec in H2. subst RR.
  rewrite sdenL_eq. unfold rden. rewrite cfgR_eq, (left_split_gen _ _ _ _ H1), den_app, rle_cells_den. cbn [Str_app].
  rewrite Str_app_assoc. reflexivity.
Qed.
End lin3e50_link.

Module lin3e87_run.
Import lin3r_round lin3t_round lin3k_phi lin3b2_rle lin3b1_jump lin3d24_leftend lin3e50_sweep lin3b2_sim lin3s14_ltape lin3e50_link lin3s11_tape
 lin3s3_ret.
Local Open Scope Z_scope. Local Open Scope N_scope.
Fixpoint blankR (R : list run) : bool := match R with [] => true | (S0, _) :: R' => blankR R' | _ => false end.
Lemma blankR_den R : blankR R = true -> den R 0inf = 0inf.
Proof.
  induction R as [|[b a] R IH]; [reflexivity|]. destruct b; cbn [blankR]; [|discriminate].
  intro H. cbn [den]. rewrite (IH H). apply lin3b2_rle.zeros_inf.
Qed.
Definition viewE (z : lscfg) (Fm : fam) (s n : N) (K : list N) : bool :=
  match z with
  | (((C, LL, S1, RR), []), []) =>
    match left_split LL with
    | Some (n', L0) =>
        (n' =? n) && runs_eqb L0 (stackN K ++ KAR) &&
        (let ph := lin3e1b_fastphi2.phiFNW2 Fm s in
         match strip (rle_cells (S0 :: flat (enc (fst ph)) ++ tc (snd ph))) RR with Some R' => blankR R' | None => false end)
    | None => false
    end
  | _ => false
  end.
Theorem viewE_ok z Fm s n K : viewE z Fm s n K = true ->
  sdenL z = rden (Fm, s, n) (ls 0inf (map N.to_nat K ++ lin3d24_leftend.KA)) 0inf.
Proof.
  destruct z as [[[[[q LL] hs] RR] Z] ZL]. unfold viewE.
  destruct q; try discriminate. destruct hs; try discriminate. destruct Z; try discriminate. destruct ZL; try discriminate.
  destruct (left_split LL) as [[n' L0]|] eqn:E1; [|discriminate].
  cbv zeta. rewrite lin3e1b_fastphi2.phiFNW2_eq.
  destruct (strip _ RR) as [R'|] eqn:E2; [|rewrite andb_false_r; discriminate].
  intro H. apply andb_prop in H as [H HB]. apply andb_prop in H as [Hn HL].
  apply N.eqb_eq in Hn. apply runs_eqb_eq in HL. subst n' L0.
  rewrite (reg_in _ _ _ _ _ _ _ _ _ E1 E2). cbn [matL matI den].
  rewrite (blankR_den _ HB), stackN_den, KAR_den, <- ls_app3. reflexivity.
Qed.
End lin3e87_run.
