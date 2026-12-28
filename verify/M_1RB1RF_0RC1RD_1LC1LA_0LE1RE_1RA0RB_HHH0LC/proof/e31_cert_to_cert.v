(* 2 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require Import c2_to_c9_glue d18_to_d26_hand d25_to_s5_absorb e0_to_e0_fastphi e19_to_e29_pass e1b_to_e1b_sim8 e28_to_xs8_can e9_to_e16_pi
 r_to_t_count s_frame_to_shed.
From L3 Require lin3e19_cert.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3e31_child.
Import Individual62 ES_v3 lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3d31_child lin3m3_child lin3r13_psi lin3s7_blk lin3s7_cells lin3r20_round
 lin3r20_jumpc lin3e0_fastphi lin3e15_psi lin3e16_child lin3e19_land lin3e19_head lin3e19_step lin3e19_chain lin3e19_can lin3e28_head lin3xs8_can List Arith
 Lia NArith ZArith Bool ListNotations.
Local Open Scope nat_scope.
Lemma psweep_01app D : forall L R, Forall (fun x => x <= 1) D ->
  lin3s_frame.psweep L (enc D ++ R) = lin3s_frame.psweep (stk D ++ L) R.
Proof.
  induction D as [|d D IH]; intros L R H; [reflexivity|].
  inversion H as [|? ? Hd HD]; subst.
  assert (ES : stk (d :: D) ++ L = stk D ++ (d + 2) :: L).
  { unfold stk. cbn [map rev]. rewrite <- app_assoc. reflexivity. }
  rewrite ES. cbn [enc]. rewrite <- app_assoc.
  destruct d as [|[|d]]; [| |lia]; cbn [dt repeat app lin3s_frame.psweep Nat.add]; apply IH; exact HD.
Qed.
Lemma psweepF v : NF v ->
  lin3s_frame.psweep [3] (enc (dg (v ++ [pA; pDp]) ++ [0%nat])) = Some (2 :: 2 :: 3 :: 3 :: 3 :: stk (dg v) ++ [3]).
Proof.
  intro Hn. rewrite dg_app. cbn [dg pdig app]. rewrite <- app_assoc. cbn [app].
  rewrite enc_app, (psweep_01app _ _ _ (dg_le1 v Hn)). reflexivity.
Qed.
Lemma resume2F v : lin3d23_casc.wfold (lin3c9_glue.c7toks (keyE 2) 2 ++ 3 :: 3 :: 3 :: stk (dg v) ++ [3]) [Tp] =
  enc (2 :: dg v ++ [1; 1; 1; 1; 1; 0]%nat).
Proof.
  cbn [keyE lin3c9_glue.c7toks app].
  assert (ES : 2 :: 3 :: 3 :: 3 :: 3 :: 3 :: stk (dg v) ++ [3] = stk (1 :: dg v ++ [1; 1; 1; 1; 1; 0]%nat)).
  { unfold stk. cbn [map rev]. rewrite !map_app, !rev_app_distr. cbn [map rev app Nat.add]. reflexivity. }
  rewrite ES.
  pose proof (walk_stk (1 :: dg v ++ [1; 1; 1; 1; 1; 0]%nat) [Tp] ltac:(discriminate) eq_refl) as W.
  rewrite (walk_wfold _ _ _ W). cbn [inc_head tl0]. rewrite app_nil_r. reflexivity.
Qed.
Lemma dg_rpu v : forall b, NF v -> b <= 1 -> b :: dg v = dg (rpu b v) ++ [lastb b v].
Proof.
  induction v as [|y v IH]; intros b Hn Hb; [reflexivity|].
  inversion Hn as [|? ? Hy Hv]; subst.
  cbn [rpu dg lastb]. rewrite (pdig_mk b (phi_ y) Hb (phi_le1 y)), (pdig_hl' y Hy).
  cbn [app]. rewrite (IH (plo y) Hv (plo_le1 y Hy)). reflexivity.
Qed.
Lemma lastb_snoc v y : forall b, lastb b (v ++ [y]) = plo y.
Proof. induction v as [|z v IH]; intro b; [reflexivity|]. cbn [app lastb]. apply IH. Qed.
Definition Rof (x : ps) (v' : list ps) : list ps := rpu (plo x) (v' ++ [pB; pB]) ++ [pB].
Lemma head2F x v' : NF (x :: v') ->
  enc (2 :: dg (x :: v') ++ [1; 1; 1; 1; 1; 0]%nat) = enc ((2 :: [phi_ x]) ++ dg (Rof x v') ++ [0%nat]).
Proof.
  intro Hn. inversion Hn as [|? ? Hx Hv]; subst. f_equal. unfold Rof.
  assert (HV : NF (v' ++ [pB; pB])) by (apply NF_app; split; [exact Hv | repeat constructor]).
  pose proof (dg_rpu (v' ++ [pB; pB]) (plo x) HV (plo_le1 x Hx)) as E.
  replace (v' ++ [pB; pB]) with ((v' ++ [pB]) ++ [pB]) in E at 3 by (rewrite <- app_assoc; reflexivity).
  rewrite lastb_snoc in E. cbn [plo] in E.
  cbn [dg app]. rewrite (pdig_hl' x Hx). cbn [app]. do 2 f_equal.
  rewrite (dg_app (rpu _ _) [pB]). cbn [dg pdig app]. rewrite <- app_assoc. cbn [app].
  assert (E2 : dg v' ++ [1; 1; 1; 1; 1; 0]%nat = dg (v' ++ [pB; pB]) ++ [1; 0]%nat).
  { rewrite dg_app. cbn [dg pdig app]. rewrite <- app_assoc. reflexivity. }
  rewrite E2.
  change (plo x :: dg (v' ++ [pB; pB]) ++ [1; 0]%nat) with ((plo x :: dg (v' ++ [pB; pB])) ++ [1; 0]%nat).
  rewrite E, <- app_assoc. reflexivity.
Qed.
Local Open Scope N_scope.
Definition GSt (P : nat) (h : N) (w : list ps) (s : N) : Prop :=
  (h = 0 \/ h = 1) /\ okG w /\ length w = P /\ 1 <= idx w /\ s = idx w + offO P h.
Lemma GSt_facts P h w s : GSt P h w s ->
  s <= 2 * LpN P /\ phiON P s = (2 :: N.to_nat h :: dg w ++ [0])%nat /\
  (psi (FO P tE) s = Ev w + Z.of_N (hvO P h) - (4 * Z.of_nat P + 9))%Z.
Proof.
  intros (Hh & Hok & Hl & H1 & ->).
  destruct (okG_blk w Hok) as (_ & Hlt & Hb). rewrite Hl in Hlt, Hb.
  assert (HF : famOK (FO P tE)) by (left; reflexivity).
  destruct (region_ok (FO P tE) h (idx w) HF Hlt H1 ltac:(discriminate) ltac:(intros _; exact Hh))
    as (R1 & R2 & R3 & R4).
  fold (offO P h) in R1, R2, R3, R4. cbn [maxSN] in R4.
  split; [exact R4|]. split.
  - unfold phiON, offO, offR. cbn [isOdd levF]. rewrite !blkFast_eq.
    destruct Hh as [-> | ->]; cbn [N.eqb Pos.eqb].
    + destruct (N.eqb_spec (idx w + (LpN P + 1)) 0); [lia|].
      destruct (N.leb_spec (idx w + (LpN P + 1)) (LpN P)); [lia|].
      replace (idx w + (LpN P + 1) - LpN P - 1) with (idx w) by lia. rewrite Hb. reflexivity.
    + destruct (N.eqb_spec (idx w + 1) 0); [lia|]. destruct (N.leb_spec (idx w + 1) (LpN P)); [|lia].
      replace (idx w + 1 - 1) with (idx w) by lia. rewrite Hb. reflexivity.
  - rewrite (psi_fam_G (FO P tE) _ HF R4) by (rewrite R2; cbn [levF]; exact Hlt).
    rewrite R1, R2, R3. cbn [levF baseF tlen tc length]. rewrite Hb.
    pose proof (LpN_q P) as HL. unfold hvO, offO, offR. cbn [isOdd levF].
    destruct Hh as [-> | ->]; cbn [N.eqb Pos.eqb]; lia.
Qed.
Lemma GSt_blk P h r : (h = 0 \/ h = 1) -> 1 <= r -> r < LpN P -> GSt P h (blkN P r) (r + offO P h).
Proof.
  intros Hh H1 Hr. unfold GSt. rewrite (idx_blkN P r Hr).
  split; [exact Hh|]. split; [apply blk_okG; exact Hr|]. split; [apply blkN_length|]. split; [exact H1 | reflexivity].
Qed.
Theorem stepb_exK P s h wb G H h' X s' k2 W1 u s2 : OSt P h wb s -> GSt P h' X s' -> 3 <= G ->
  (Ev X + Z.of_N (hvO P h') + Z.of_N G = Z.of_N (Tv wb) - 4 * Z.of_N (nfrz wb) + Z.of_N (hvO P h) + 2)%Z ->
  rndK k2 (X ++ [pDp]) = Some (W1, u) -> OSt (S P) h' W1 s2 -> N.of_nat u <= H ->
  stepb P s G H (s - s', 2%nat, k2, S P, s2) = Some (H - N.of_nat u).
Proof.
  intros HS HG HG3 E HR HS2 Hu.
  destruct (OSt_facts _ _ _ _ HS) as (Hs & Hs1 & _ & _ & _ & _ & Hpsi).
  destruct (GSt_facts _ _ _ _ HG) as (Hs' & Hphi' & Hpsi').
  destruct (OSt_facts _ _ _ _ HS2) as (Hs2 & _ & _ & _ & _ & Hphi2 & _).
  assert (Hh' : h' = 0 \/ h' = 1) by (destruct HG as (Hh & _); exact Hh).
  assert (Epsi : (psi (FO P tE) s' = psi (FO P tE) s - Z.of_N (G - 2))%Z) by lia.
  assert (HG2 : 1 <= G - 2) by lia.
  destruct (land (FO P tE) s s' (G - 2) (or_introl eq_refl) Hs Hs' HG2 Epsi) as [Hle Hus].
  unfold stepb.
  assert (B1 : ((s - s' <=? s) && (s <=? 2 * LpN P) && (usedFN (FO P tE) s (s - s') + N.of_nat 2 =? G))%bool = true).
  { rewrite Hus. apply andb_true_intro; split; [apply andb_true_intro; split|]; [apply N.leb_le | apply N.leb_le | apply N.eqb_eq]; lia. }
  rewrite B1. replace (s - (s - s')) with s' by lia.
  rewrite Hphi', snoc_word.
  assert (HH : Forall (fun x => (x <= 1)%nat) [N.to_nat h']).
  { constructor; [destruct Hh' as [-> | ->]; cbn; lia | constructor]. }
  pose proof (rndK_iterC [N.to_nat h'] HH k2 _ _ _ HR) as HI.
  change (2 :: [N.to_nat h'] ++ dg (X ++ [pDp]) ++ [0])%nat with (2 :: N.to_nat h' :: dg (X ++ [pDp]) ++ [0])%nat in HI.
  rewrite HI.
  change (2 :: [N.to_nat h'] ++ dg W1 ++ [0])%nat with (2 :: N.to_nat h' :: dg W1 ++ [0])%nat.
  rewrite <- Hphi2, rts_eqb_refl.
  assert (B2 : (N.of_nat u <=? H) = true) by (apply N.leb_le; exact Hu).
  assert (B3 : (s2 <=? 2 * LpN (S P)) = true) by (apply N.leb_le; exact Hs2).
  rewrite B2, B3. reflexivity.
Qed.
Definition VZ (P : nat) (h : N) (w : list ps) : Z := (Z.of_N (Tv w) + Z.of_N (hvO P h) - 4 * Z.of_N (nfrz w))%Z.
Fixpoint VfinZ (G : N) (Hs : list N) (V : Z) : Z :=
  match Hs with H :: Hs' => VfinZ H Hs' (4 * (V + 2 - Z.of_N G) - 4)%Z | [] => (16 * V - 84)%Z end.
Lemma nfrz_snoc u v : NF u -> nfrz (u ++ v) = nfrz v.
Proof. induction 1 as [|x w Hx _ IH]; [reflexivity|]. cbn [app nfrz]. rewrite Hx, IH. reflexivity. Qed.
Theorem chain_exV Hs : forall P h wb s G, OSt P h wb s -> ChOK P h wb G Hs ->
  exists cs fin sf hf wf, chainb P s G Hs cs fin = Some ((P + length Hs + 2)%nat, sf, 4%nat) /\
    OSt (P + length Hs + 2) hf wf sf /\ VZ (P + length Hs + 2) hf wf = VfinZ G Hs (VZ P h wb).
Proof.
  induction Hs as [|H Hs IH]; intros P h wb s G HS HC.
  - destruct HC as (-> & u & Hu & ->).
    destruct (finalb_ex P s h u HS Hu) as [F HSf].
    exists (@nil step), (1, 2%nat, 3%nat, S (S P), valW (u ++ [pC; pA; pC; pA; pDp]) + offO (S (S P)) h),
      (valW (u ++ [pC; pA; pC; pA; pDp]) + offO (S (S P)) h), h, (u ++ [pC; pA; pC; pA; pDp]).
    cbn [length chainb VfinZ]. replace (P + 0 + 2)%nat with (S (S P)) by lia. split; [exact F|]. split; [exact HSf|].
    unfold VZ. rewrite !Tv_app, !(nfrz_snoc u _ Hu), !hvO_S. cbn [length Tv tdg nfrz nfz].
    change (4 ^ N.of_nat 5) with 1024. change (4 ^ N.of_nat 4) with 256. change (4 ^ N.of_nat 3) with 64.
    change (4 ^ N.of_nat 2) with 16. change (4 ^ N.of_nat 1) with 4. lia.
  - destruct HC as (h' & w' & Hn & Hok & Hl & Hh & HG & E & HC').
    destruct (stepb_ex P s h wb G H h' w' HS Hn Hok Hl Hh HG E) as [St HS2].
    destruct (IH _ _ _ _ _ HS2 HC') as (cs & fin & sf & hf & wf & Ec & HSf & EV).
    exists ((s - (valW w' + offO P h'), 2%nat, 0%nat, S P, valW (w' ++ [pDp]) + offO (S P) h') :: cs), fin, sf, hf, wf.
    cbn [length chainb VfinZ]. rewrite St.
    replace (P + S (length Hs) + 2)%nat with (S P + length Hs + 2)%nat by lia. split; [exact Ec|]. split; [exact HSf|].
    rewrite EV. f_equal. unfold VZ. rewrite Tv_app, (nfrz_Dp w' Hn), hvO_S. cbn [length Tv tdg].
    change (4 ^ N.of_nat 1) with 4. lia.
Qed.
Theorem chainK_ex P s h wb G H Hs h' X s' k2 W1 u s2 : OSt P h wb s -> GSt P h' X s' -> 3 <= G ->
  (Ev X + Z.of_N (hvO P h') + Z.of_N G = Z.of_N (Tv wb) - 4 * Z.of_N (nfrz wb) + Z.of_N (hvO P h) + 2)%Z ->
  rndK k2 (X ++ [pDp]) = Some (W1, u) -> OSt (S P) h' W1 s2 -> N.of_nat u <= H ->
  ChOK (S P) h' W1 (H - N.of_nat u) Hs ->
  exists cs fin sf hf wf, chainb P s G (H :: Hs) cs fin = Some ((P + length Hs + 3)%nat, sf, 4%nat) /\
    OSt (P + length Hs + 3) hf wf sf /\ VZ (P + length Hs + 3) hf wf = VfinZ (H - N.of_nat u) Hs (VZ (S P) h' W1).
Proof.
  intros HS HG HG3 E HR HS2 Hu HC.
  pose proof (stepb_exK P s h wb G H h' X s' k2 W1 u s2 HS HG HG3 E HR HS2 Hu) as E1.
  destruct (chain_exV Hs (S P) h' W1 s2 (H - N.of_nat u) HS2 HC) as (cs & fin & sf & hf & wf & Ec & HSf & EV).
  replace (S P + length Hs + 2)%nat with (P + length Hs + 3)%nat in Ec, HSf, EV by lia.
  exists ((s - s', 2%nat, k2, S P, s2) :: cs), fin, sf, hf, wf. split; [|split; [exact HSf | exact EV]].
  cbn [chainb]. rewrite E1. exact Ec.
Qed.
Definition VoutZ (P : nat) (eb : N) : Z := VfinZ (Gq (S P - 3)) (Hq (S P - 3)) (4 * Z.of_N eb - 4)%Z.
Theorem tailK_ex P k0 j h0 W0 s0 G0 h1 r1 k2 W1 u eb : let n := S P in
  (2 <= P)%nat -> (1 <= k0)%nat -> (k0 <= j)%nat -> (2 * k0 + j + 2 <= n)%nat -> 8 * N.of_nat n + 7 <= p4 k0 ->
  OSt n h0 W0 s0 -> 3 <= G0 ->
  (h1 = 0 \/ h1 = 1) -> 1 <= r1 -> r1 < LpN n ->
  (Ev (blkN n r1) + Z.of_N (hvO n h1) + Z.of_N G0 = Z.of_N (Tv W0) - 4 * Z.of_N (nfrz W0) + Z.of_N (hvO n h0) + 2)%Z ->
  rndK k2 (blkN n r1 ++ [pDp]) = Some (W1, u) ->
  NF W1 -> okW W1 -> length W1 = S n ->
  N.of_nat u + 3 <= 6 * LpN (n - 2) ->
  eb + (6 * LpN (n - 2) - N.of_nat u) = Tv W1 + hvO (S n) h1 + 2 ->
  eb mod 4 = 0 -> p4 (n - 1) <= eb -> eb < 2 * p4 (S (S n)) ->
  okW (lowW eb j) -> Tv (lowW eb j) + 4 * N.of_nat n + 15 <= p4 (S j) ->
  exists cs fin sf hf wf, chainb n s0 G0 (gapsN (P - 1) ++ [6]) cs fin = Some ((2 * P + 3)%nat, sf, 4%nat) /\
    OSt (2 * P + 3) hf wf sf /\ VZ (2 * P + 3) hf wf = VoutZ P eb.
Proof.
  intros n HP Hk0 Hkj Hn Hsz HS HG3 Hh1 Hr1 Hr1L EX HR HN1 Hok1 Hl1 Hu Eeb Hb4 Hblo Hbhi Hwb Hcb.
  assert (Hn3 : (3 <= n)%nat) by (unfold n; clear - HP; lia).
  destruct (climb3 n k0 j eb Hk0 Hkj Hn Hsz Hb4 Hwb Hcb ltac:(pose proof (p4_pos (n - 1)); clear - Hblo H; lia) Hbhi) as [Hok2 HC2].
  destruct (dec_val (S n) eb Hb4 Hbhi) as [Hh2 Ev2].
  assert (EG : gapsN (P - 1) ++ [6] = Gq (n - 2) :: Hq (n - 2)).
  { rewrite <- Hq_S. unfold n. clear - HP. destruct P as [|P']; [lia|].
    replace (S (S P') - 2)%nat with P' by lia. replace (S P' - 1)%nat with P' by lia. reflexivity. }
  assert (EH : Hq (n - 2) = Gq (n - 3) :: Hq (n - 3)).
  { replace (n - 2)%nat with (S (n - 3)) by (clear - Hn3; lia). apply Hq_S. }
  assert (EGq : Gq (n - 2) = 6 * LpN (n - 2)).
  { replace (n - 2)%nat with (S (n - 3)) by (clear - Hn3; lia). reflexivity. }
  rewrite EG.
  pose proof (GSt_blk n h1 r1 Hh1 Hr1 Hr1L) as HG.
  pose proof (OSt_NF (S n) h1 W1 HN1 Hok1 Hl1 ltac:(clear - Hn3 n;lia) Hh1) as HS1.
  assert (HC : ChOK (S n) h1 W1 (Gq (n - 2) - N.of_nat u) (Hq (n - 2))).
  { rewrite EH, EGq. cbn [ChOK]. exists (hOf (S n) eb), (lowW eb (S n)).
    split; [apply NF_lowW|]. split; [exact Hok2|]. split; [apply lowW_length|]. split; [exact Hh2|].
    split; [clear - Hu; lia|]. split; [|exact HC2].
    rewrite (nfrz_NF W1 HN1). clear - Ev2 Eeb Hu. lia. }
  assert (Hu' : N.of_nat u <= Gq (n - 2)) by (rewrite EGq; clear - Hu; lia).
  destruct (chainK_ex n s0 h0 W0 G0 (Gq (n - 2)) (Hq (n - 2)) h1 (blkN n r1) (r1 + offO n h1) k2 W1 u
              (valW W1 + offO (S n) h1) HS HG HG3 EX HR HS1 Hu' HC) as (cs & fin & sf & hf & wf & Ec & HSf & EV).
  assert (EL : (n + length (Hq (n - 2)) + 3 = 2 * P + 3)%nat).
  { assert (LH : forall q, length (Hq q) = q).
    { intro q. destruct q as [|q']; [reflexivity|]. cbn [Hq]. rewrite length_app, gapsN_len. cbn. clear;lia. }
    rewrite LH. unfold n. clear - HP. lia. }
  rewrite EL in Ec, HSf, EV. exists cs, fin, sf, hf, wf. split; [exact Ec|]. split; [exact HSf|].
  rewrite EV. unfold VoutZ. fold n. rewrite EH. cbn [VfinZ]. f_equal.
  unfold VZ. rewrite (nfrz_NF W1 HN1). rewrite EGq. clear - Eeb Hu. lia.
Qed.
Theorem cert_F2 P rho gbc c Yd x v' kr ur W0 k0 j h1 r1 k2 W1 u eb : let n := S P in
  let wJ := (x :: v') ++ [pA; pDp] in let h0 := N.of_nat (phi_ x) in
  (2 <= P)%nat -> rho <= LpN n - 1 -> 3 <= gbc ->
  dsweep (VplN n) tE = Some (Yd, tE, c) ->
  rts_eqb Yd (enc (lin3e1b_fastphi2.phiONW2 P (2 * lin3e0_fastphi.LpF P - 2))) = true ->
  NF (x :: v') -> okW wJ -> length wJ = n ->
  (psi (FE n tE) (valW wJ) = psi (FE n tE) rho - Z.of_N (gbc - 2))%Z ->
  rndK kr (Rof x v') = Some (W0, ur) ->
  NF W0 -> okW W0 -> length W0 = n -> N.of_nat ur + 3 <= 6 * LpN P ->
  (1 <= k0)%nat -> (k0 <= j)%nat -> (2 * k0 + j + 2 <= n)%nat -> 8 * N.of_nat n + 7 <= p4 k0 ->
  (h1 = 0 \/ h1 = 1) -> 1 <= r1 -> r1 < LpN n ->
  (Ev (blkN n r1) + Z.of_N (hvO n h1) + Z.of_N (6 * LpN P - N.of_nat ur) =
   Z.of_N (Tv W0) + Z.of_N (hvO n h0) + 2)%Z ->
  rndK k2 (blkN n r1 ++ [pDp]) = Some (W1, u) ->
  NF W1 -> okW W1 -> length W1 = S n ->
  N.of_nat u + 3 <= 6 * LpN (n - 2) ->
  eb + (6 * LpN (n - 2) - N.of_nat u) = Tv W1 + hvO (S n) h1 + 2 ->
  eb mod 4 = 0 -> p4 (n - 1) <= eb -> eb < 2 * p4 (S (S n)) ->
  okW (lowW eb j) -> Tv (lowW eb j) + 4 * N.of_nat n + 15 <= p4 (S j) ->
  exists ct sf inc hf wf, childChk P rho gbc ct = Some ((2 * P + 3)%nat, sf, 4%nat, inc, c) /\
    OSt (2 * P + 3) hf wf sf /\ VZ (2 * P + 3) hf wf = VoutZ P eb.
Proof.
  intros n wJ h0 HP Hr Hg Ed EY Hn Hok Hl Epsi HR0 HN0 Hok0 Hl0 Hur Hk0 Hkj Hnn Hsz Hh1 Hr1 Hr1L EX HR1 HN1 Hok1 Hl1 Hu
         Eeb Hb4 Hblo Hbhi Hwb Hcb.
  assert (Hh0 : h0 = 0 \/ h0 = 1) by (unfold h0; destruct x; cbn; auto).
  assert (HS0 : OSt n h0 W0 (valW W0 + offO n h0)) by (apply OSt_NF; [exact HN0 | exact Hok0 | exact Hl0 | unfold n; (clear - HP; lia) | exact Hh0]).
  assert (EX' : (Ev (blkN n r1) + Z.of_N (hvO n h1) + Z.of_N (6 * LpN P - N.of_nat ur) =
                 Z.of_N (Tv W0) - 4 * Z.of_N (nfrz W0) + Z.of_N (hvO n h0) + 2)%Z)
    by (rewrite (nfrz_NF W0 HN0); (clear - EX HP Hg Hu Hur h0 n; lia)).
  destruct (tailK_ex P k0 j h0 W0 _ (6 * LpN P - N.of_nat ur) h1 r1 k2 W1 u eb HP Hk0 Hkj Hnn Hsz HS0 ltac:((clear - HP Hg Hu Hur n; lia))
              Hh1 Hr1 Hr1L EX' HR1 HN1 Hok1 Hl1 Hu Eeb Hb4 Hblo Hbhi Hwb Hcb) as (cs & fin & sf & hf & wf & Ec & HSf & EV).
  fold n in Ec.
  assert (HE : ESt n wJ (valW wJ)).
  { unfold ESt. split; [exact Hok|]. split.
    - unfold wJ. replace ((x :: v') ++ [pA; pDp]) with (((x :: v') ++ [pA]) ++ [pDp]) by (rewrite <- app_assoc; reflexivity).
      apply fzl_Dp. apply NF_app. split; [exact Hn | repeat constructor].
    - split; [exact Hl|]. split; [unfold n; (clear - HP; lia) | reflexivity]. }
  destruct HE as (_ & Hf & _ & _ & _).
  assert (HH : Forall (fun y => (y <= 1)%nat) [phi_ x]) by (constructor; [apply phi_le1 | constructor]).
  pose proof (rndK_iterC [phi_ x] HH kr _ _ _ HR0) as HI.
  destruct (cert_exA (fun sf => exists hf wf, OSt (2 * P + 3) hf wf sf /\ VZ (2 * P + 3) hf wf = VoutZ P eb)
    P rho gbc c Yd 2 kr ur wJ h0 W0 2 (3 :: 3 :: 3 :: stk (dg (x :: v')) ++ [3])%nat) as (ct & sf' & inc & E & hf' & wf' & E1 & E2); try assumption.
  - clear;lia.
  - unfold wJ. exact (psweepF (x :: v') Hn).
  - repeat (constructor; [(clear;lia)|]). apply Forall_app. split; [apply stk_ge2 | repeat constructor].
  - rewrite resume2F, (head2F x v' Hn). unfold h0. rewrite Nat2N.id. exact HI.
  - clear - Hur;lia.
  - exists cs, fin, sf. split; [exact Ec|]. exists hf, wf. split; assumption.
  - exists ct, sf', inc, hf', wf'. split; [exact E|]. split; assumption.
Qed.
End lin3e31_child.

Module lin3e31_cert.
Import lin3t_round lin3k_phi lin3b1_jump lin3m3_child lin3r13_psi lin3s7_blk lin3s7_cells lin3r20_jumpc lin3e0_fastphi lin3e15_psi lin3e19_land lin3e19_can
 lin3e19_cert lin3e28_head lin3e31_child.
Local Open Scope N_scope.
Definition wsplit (w : list ps) : option (ps * list ps) :=
  match rev w with
  | pD :: pA :: r => match rev r with x :: v' => Some (x, v') | [] => None end
  | _ => None
  end.
Lemma wsplit_ok w x v' : wsplit w = Some (x, v') -> w = (x :: v') ++ [pA; pD].
Proof.
  unfold wsplit. destruct (rev w) as [|a [|b r]] eqn:E; try discriminate; [destruct a; discriminate|].
  destruct a; try discriminate. destruct b; try discriminate.
  destruct (rev r) as [|y u] eqn:E2; [discriminate|]. intro H. injection H as -> ->.
  rewrite <- (rev_involutive w), E. cbn [rev]. rewrite E2, <- app_assoc. reflexivity.
Qed.
Definition certF2B (P : nat) (Yg : N) (kr k0 j : nat) (h1 r1 : N) (k2 : nat) : bool :=
  let n := S P in
  match wsplit (lowW (Yg + 4) n) with
  | Some (x, v') =>
    match rndK kr (Rof x v'), rndK k2 (blkN n r1 ++ [pDp]) with
    | Some (W0, ur), Some (W1, u) =>
      let h0 := N.of_nat (phi_ x) in
      let G1 := 6 * LpN (n - 2) - N.of_nat u in
      let eb := Tv W1 + hvO (S n) h1 + 2 - G1 in
      (Nat.leb 2 P && ((Yg + 4) mod 4 =? 0) && (Yg + 4 <? p4 (S n)) && okb ((x :: v') ++ [pA; pDp]) &&
       nfb W0 && okb W0 && Nat.eqb (length W0) n && (N.of_nat ur + 3 <=? 6 * LpN P) &&
       Nat.leb 1 k0 && Nat.leb k0 j && Nat.leb (2 * k0 + j + 2) n && (8 * N.of_nat n + 7 <=? p4 k0) &&
       ((h1 =? 0) || (h1 =? 1)) && (1 <=? r1) && (r1 <? LpN n) &&
       Z.eqb (Ev (blkN n r1) + Z.of_N (hvO n h1) + Z.of_N (6 * LpN P - N.of_nat ur))
             (Z.of_N (Tv W0) + Z.of_N (hvO n h0) + 2) &&
       nfb W1 && okb W1 && Nat.eqb (length W1) (S n) && (N.of_nat u + 3 <=? 6 * LpN (n - 2)) &&
       (G1 <=? Tv W1 + hvO (S n) h1 + 2) && (eb mod 4 =? 0) && (p4 (n - 1) <=? eb) && (eb <? 2 * p4 (S (S n))) &&
       okb (lowW eb j) && (Tv (lowW eb j) + 4 * N.of_nat n + 15 <=? p4 (S j)))%bool
    | _, _ => false
    end
  | None => false
  end.
Definition ebF (P : nat) (h1 r1 : N) (k2 : nat) : N :=
  match rndK k2 (blkN (S P) r1 ++ [pDp]) with
  | Some (W1, u) => Tv W1 + hvO (S (S P)) h1 + 2 - (6 * LpN (S P - 2) - N.of_nat u)
  | None => 0
  end.
Theorem certF2_ok P rho gbc Yg kr k0 j h1 r1 k2 c Yd : certF2B P Yg kr k0 j h1 r1 k2 = true ->
  rho <= LpN (S P) - 1 -> 3 <= gbc ->
  (Z.of_N Yg = psi (FE (S P) tE) rho - Z.of_N gbc + (4 * Z.of_nat (S P) + 8) + 2)%Z ->
  dsweep (VplN (S P)) tE = Some (Yd, tE, c) ->
  rts_eqb Yd (enc (lin3e1b_fastphi2.phiONW2 P (2 * lin3e0_fastphi.LpF P - 2))) = true ->
  exists ct sf inc hf wf, childChk P rho gbc ct = Some ((2 * P + 3)%nat, sf, 4%nat, inc, c) /\
    OSt (2 * P + 3) hf wf sf /\ VZ (2 * P + 3) hf wf = VoutZ P (ebF P h1 r1 k2).
Proof.
  unfold certF2B, ebF. cbv zeta. intros H Hr Hg EY Ed EYd.
  destruct (wsplit (lowW (Yg + 4) (S P))) as [[x v']|] eqn:EW; [|discriminate].
  destruct (rndK kr (Rof x v')) as [[W0 ur]|] eqn:ER0; [|discriminate].
  destruct (rndK k2 (blkN (S P) r1 ++ [pDp])) as [[W1 u]|] eqn:ER1; [|discriminate].
  repeat (apply andb_prop in H as [H ?]).
  repeat match goal with
  | H : Nat.leb _ _ = true |- _ => apply Nat.leb_le in H
  | H : Nat.eqb _ _ = true |- _ => apply Nat.eqb_eq in H
  | H : N.leb _ _ = true |- _ => apply N.leb_le in H
  | H : N.ltb _ _ = true |- _ => apply N.ltb_lt in H
  | H : N.eqb _ _ = true |- _ => apply N.eqb_eq in H
  | H : Z.eqb _ _ = true |- _ => apply Z.eqb_eq in H
  | H : okb _ = true |- _ => apply okb_ok in H
  | H : nfb _ = true |- _ => apply nfb_NF in H
  end.
  pose proof (wsplit_ok _ _ _ EW) as Ew.
  assert (HNw : NF ((x :: v') ++ [pA; pD])) by (rewrite <- Ew; apply NF_lowW).
  assert (Hn : NF (x :: v')) by (apply NF_app in HNw; exact (proj1 HNw)).
  assert (Hlw : length ((x :: v') ++ [pA; pD]) = S P) by (rewrite <- Ew; apply lowW_length).
  assert (Hl : length ((x :: v') ++ [pA; pDp]) = S P) by (rewrite length_app in Hlw |- *; exact Hlw).
  assert (HTv : Tv ((x :: v') ++ [pA; pDp]) = Yg + 4).
  { replace ((x :: v') ++ [pA; pDp]) with (((x :: v') ++ [pA]) ++ [pDp]) by (rewrite <- app_assoc; reflexivity).
    rewrite (Tv_last0 _ pDp eq_refl), <- app_assoc. cbn [app]. change (x :: v' ++ [pA; pD]) with ((x :: v') ++ [pA; pD]).
    rewrite <- Ew.
    destruct (dec_val (S P) (Yg + 4) ltac:(assumption) ltac:(clear - H H18 H23 H6;lia)) as [_ E].
    unfold hOf in E. rewrite N.div_small in E by assumption. unfold hvO in E. clear - E H H18 H4 H6;lia. }
  assert (Hnf : nfrz ((x :: v') ++ [pA; pDp]) = 1).
  { replace ((x :: v') ++ [pA; pDp]) with (((x :: v') ++ [pA]) ++ [pDp]) by (rewrite <- app_assoc; reflexivity).
    apply nfrz_Dp. apply NF_app. split; [exact Hn | repeat constructor]. }
  assert (HE : ESt (S P) ((x :: v') ++ [pA; pDp]) (valW ((x :: v') ++ [pA; pDp]))).
  { unfold ESt. split; [assumption|]. split.
    - replace ((x :: v') ++ [pA; pDp]) with (((x :: v') ++ [pA]) ++ [pDp]) by (rewrite <- app_assoc; reflexivity).
      apply fzl_Dp. apply NF_app. split; [exact Hn | repeat constructor].
    - split; [exact Hl|]. split; [(clear - H;lia) | reflexivity]. }
  destruct (ESt_facts _ _ _ HE) as (_ & _ & Hpsi). rewrite HTv, Hnf in Hpsi.
  assert (Hh1 : h1 = 0 \/ h1 = 1).
  { match goal with H : (_ || _)%bool = true |- _ => apply orb_prop in H as [H|H]; apply N.eqb_eq in H; auto end. }
  apply (cert_F2 P rho gbc c Yd x v' kr ur W0 k0 j h1 r1 k2 W1 u
           (Tv W1 + hvO (S (S P)) h1 + 2 - (6 * LpN (S P - 2) - N.of_nat u))); try assumption; try (clear - EY H H11 H12 H18 H4 H5 H6 Hg Hpsi;lia).
Qed.
Theorem certF2_dec P rho gbc Yg kr k0 j h1 r1 k2 : debB P = true -> certF2B P Yg kr k0 j h1 r1 k2 = true ->
  rho <= LpN (S P) - 1 -> 3 <= gbc ->
  (Z.of_N Yg = psi (FE (S P) tE) rho - Z.of_N gbc + (4 * Z.of_nat (S P) + 8) + 2)%Z ->
  exists ct sf inc hf wf, childChk P rho gbc ct = Some ((2 * P + 3)%nat, sf, 4%nat, inc, debc P) /\
    OSt (2 * P + 3) hf wf sf /\ VZ (2 * P + 3) hf wf = VoutZ P (ebF P h1 r1 k2).
Proof.
  intros Hd H Hr Hg EY. destruct (debB_spec P Hd) as (Yd & Ed & EYd).
  exact (certF2_ok P rho gbc Yg kr k0 j h1 r1 k2 _ Yd H Hr Hg EY Ed EYd).
Qed.
End lin3e31_cert.
