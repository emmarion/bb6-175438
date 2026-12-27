(* 5 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_d1_level2 b2_to_e25_far2 b2_to_r6_sym c0_to_c0_closure c1_to_e25_sim e22_to_e55_even e50_to_e87_run s_collision_to_shed.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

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
Lemma vKN_ge2 k : forall p, Forall (le 2) (map N.to_nat (vKN p k)).
Proof.
  induction k as [|k IH]; intro p; [constructor|]. cbn [vKN map]. constructor; [cbv; lia|].
  constructor; [lia|apply IH].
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
  apply tailO; [apply vKN_ge2|rewrite tok_nat; lia|apply forallb_le2; exact E4].
Qed.
End lin3e52_odd.

Module lin3e52_even.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3s3_fdesc lin3d24_leftend lin3d38_level0 lin3e23_body lin3e50_sweep lin3e51_blife
 lin3e52_odd.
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
  set (p := q - 1) in *. assert (Eq : q = S p) by (unfold p; lia). assert (Hp : 1 <= p) by lia.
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
  assert (EG : G = b + (D + g)).
  { unfold b, D. unfold b in LC. lia. }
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

Module lin3e53_e3.
(* Short forms for long numbers: a list of runs of hexadecimal digits (used by lin3z04_num4). *)
Import lin3b1_jump lin3e50_sweep lin3e52_even.
Local Open Scope N_scope.
Fixpoint e3_push (h : Hexadecimal.uint) (a : N) : N :=
  match h with
  | Hexadecimal.Nil => a
  | Hexadecimal.D0 h => e3_push h (N.double (N.double (N.double (N.double a))))
  | Hexadecimal.D1 h => e3_push h (N.succ_double (N.double (N.double (N.double a))))
  | Hexadecimal.D2 h => e3_push h (N.double (N.succ_double (N.double (N.double a))))
  | Hexadecimal.D3 h => e3_push h (N.succ_double (N.succ_double (N.double (N.double a))))
  | Hexadecimal.D4 h => e3_push h (N.double (N.double (N.succ_double (N.double a))))
  | Hexadecimal.D5 h => e3_push h (N.succ_double (N.double (N.succ_double (N.double a))))
  | Hexadecimal.D6 h => e3_push h (N.double (N.succ_double (N.succ_double (N.double a))))
  | Hexadecimal.D7 h => e3_push h (N.succ_double (N.succ_double (N.succ_double (N.double a))))
  | Hexadecimal.D8 h => e3_push h (N.double (N.double (N.double (N.succ_double a))))
  | Hexadecimal.D9 h => e3_push h (N.succ_double (N.double (N.double (N.succ_double a))))
  | Hexadecimal.Da h => e3_push h (N.double (N.succ_double (N.double (N.succ_double a))))
  | Hexadecimal.Db h => e3_push h (N.succ_double (N.succ_double (N.double (N.succ_double a))))
  | Hexadecimal.Dc h => e3_push h (N.double (N.double (N.succ_double (N.succ_double a))))
  | Hexadecimal.Dd h => e3_push h (N.succ_double (N.double (N.succ_double (N.succ_double a))))
  | Hexadecimal.De h => e3_push h (N.double (N.succ_double (N.succ_double (N.succ_double a))))
  | Hexadecimal.Df h => e3_push h (N.succ_double (N.succ_double (N.succ_double (N.succ_double a))))
  end.
(* the digits h, k times *)
Definition e3_r (h : Number.uint) (k : N) := (h, k).
Arguments e3_r h%_hex_uint_scope k%_N_scope.
Fixpoint e3_runs (l : list (Number.uint * N)) (a : N) : N :=
  match l with
  | (Number.UIntHexadecimal h, k) :: l' => e3_runs l' (N.iter k (e3_push h) a)
  | _ => a
  end.
Definition e3_mp0 : N := 0x55f4ccab77777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777777d16fb86fffcaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaacc52048b05b4cccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccae2409356c1dddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddcd9b7.
Definition e3_P : nat := N.to_nat 1022327.
End lin3e53_e3.

Module lin3e202_blank.
Import Individual62.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition beyond := lin3e52_even.fzV lin3e53_e3.e3_P 0inf.
End lin3e202_blank.

Module lin3e53_q3.
Import lin3b1_jump lin3e25_body lin3e52_even.
Local Open Scope N_scope.
Lemma Fin_fzV P : Fin (fzV P 0inf).
Proof.
  unfold fzV. apply (Fin_app [S1;S1;S1;S1;S1;S1;S1]). rewrite rs_flat. apply Fin_app. apply Fin_app. exact (Fin_den []).
Qed.
End lin3e53_q3.
