(* 5 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_e25_far2 c0_to_c0_closure d31_to_e16_pi d40_to_r20_jumpc e12_to_e17_bval e17_to_e19_step.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e48_abse.
Import lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3r20_round lin3r20_jumpc lin3r13_psi lin3e15_psi lin3e15_cross lin3e17_abs.
Local Open Scope N_scope.
Definition regE (w : list ps) : list rt := enc ((2 :: []) ++ dg w ++ [0])%nat.
Lemma regE_phi P w : okG w -> length w = P ->
  enc (fst (phiFN (FE P t1) (idx w))) = regE w /\ snd (phiFN (FE P t1) (idx w)) = t1.
Proof.
  intros Hok Hl. destruct (okG_blk w Hok) as (_ & _ & Hb). rewrite Hl in Hb.
  split; [|reflexivity]. cbn [phiFN fst]. unfold phiEN. rewrite blkFast_eq, Hb. reflexivity.
Qed.
Lemma psiE_G P w : okG w -> length w = P -> psi (FE P t1) (idx w) = (Ev w - Z.of_N (baseF (FE P t1)) + 2 * Z.of_nat P)%Z.
Proof.
  intros Hok Hl. destruct (okG_blk w Hok) as (_ & Hlt & Hb). rewrite Hl in Hlt, Hb.
  pose proof (psi_fam_G (FE P t1) (idx w) (or_intror eq_refl)) as E. cbn [maxSN levF] in E.
  unfold rrF, offF, hdF, rrF in E. cbn [isOdd] in E. rewrite Hb in E. specialize (E ltac:(lia) Hlt). rewrite E. lia.
Qed.
Definition okI (w : list ps) : bool := match okGS w with Some (l, sl) => sl + 2 <=? l | None => false end.
Lemma okI_ok w : okI w = true -> okG w /\ 1 <= idx w.
Proof.
  unfold okI. destruct (okGS w) as [[l sl]|] eqn:E; [|discriminate]. intro H. apply N.leb_le in H.
  destruct (okGS_ok w l sl E) as (A & _ & _ & B). split; [exact A|lia].
Qed.
Definition candX (P : nat) (T : Z) : option (list ps) :=
  let W := lowU P (Z.to_N T / 4) [] in
  if (tchk P T && okI W)%bool then Some W else
  let W4 := lowU P (Z.to_N (T + 4) / 4) [] in
  let X := removelast W4 ++ [pDp] in
  if (Nat.leb 1 P && tchk P (T + 4) && isDb (lastP W4) && okI X)%bool then Some X else None.
Fixpoint normG (fuel : nat) (Z : list ps) (j k : N) : option (list ps * N * N) :=
  if okI Z then Some (Z, j, k) else
  match fuel with
  | O => None
  | S f => match rnd Z with (Z', false, e) => normG f Z' (j + 1) (if e then k + 1 else k) | _ => None end
  end.
Lemma normG_val fuel : forall Z j k Zf j' k', normG fuel Z j k = Some (Zf, j', k') ->
  okG Zf /\ 1 <= idx Zf /\ length Zf = length Z /\ Ev Zf = (Ev Z - 4 * Z.of_N (k' - k))%Z /\ k <= k' /\ j <= j'.
Proof.
  induction fuel as [|f IH]; intros Z j k Zf j' k' H; cbn [normG] in H; destruct (okI Z) eqn:K;
    try (injection H as <- <- <-; destruct (okI_ok _ K); repeat split; try assumption; try lia;
         replace (k - k) with 0 by lia; lia); try discriminate.
  destruct (rnd Z) as [[Z' c] e] eqn:E. destruct c; [discriminate|].
  destruct (lin3e17_any.rnd_law _ _ _ _ E) as (L & EE & _). rewrite <- !lin3e17_any.Ew_Ev in EE. cbn [lin3e17_any.b2z] in EE.
  destruct (IH _ _ _ _ _ _ H) as (A & B & C & D & F & G).
  split; [exact A|]. split; [exact B|]. split; [lia|]. destruct e; cbn [lin3e17_any.b2z] in EE; (split; [lia|split; lia]).
Qed.
Fixpoint absI (I : Z) (hs : list N) : Z := match hs with [] => I | h :: hs' => absI (4 * I + 4 - Z.of_N h) hs' end.
Fixpoint sumN (hs : list N) : N := match hs with [] => 0 | h :: hs' => h + sumN hs' end.
End lin3e48_abse.

Module lin3e49_te.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3c3_marker lin3s7_blk lin3e15_psi lin3e17_word lin3e48_abse.
Local Open Scope N_scope.
Definition pb (b : N) : ps := if b =? 0 then pC else if b =? 1 then pD else pDp.
Lemma pb_cases b : b <= 2 -> (b = 0 /\ pb b = pC) \/ (b = 1 /\ pb b = pD) \/ (b = 2 /\ pb b = pDp).
Proof.
  intro H. destruct (N.eq_dec b 0) as [->|]; [left; auto|]. destruct (N.eq_dec b 1) as [->|]; [right; left; auto|].
  right; right. assert (b = 2) by lia. subst. auto.
Qed.
Lemma cells_pb X b : b <= 2 -> cellsW (X ++ [pb b]) = cellsW X + b.
Proof. intro H. rewrite cellsW_app'. destruct (pb_cases b H) as [[-> ->]|[[-> ->]|[-> ->]]]; cbn; lia. Qed.
Section TE.
Variable U : list nat.
Hypothesis HU : Forall (fun x => (x <= 1)%nat) U.
Definition rg (w : list ps) : list rt := enc ((2 :: U) ++ dg w ++ [0])%nat.
Fixpoint rndG (fuel : nat) (w : list ps) (g j : N) : option (list ps * N * N) :=
  if g <? 4 then Some (w, g, j) else
  match fuel with
  | O => None
  | S f => match rnd w with (w', false, e) => rndG f w' (if e then g - 4 else g) (j + 1) | _ => None end
  end.
Lemma normG_runT fuel : forall Z j k Zf j' k' l n r, normG fuel Z j k = Some (Zf, j', k') ->
  cfgR l n (rg Z) (tc tE *> [S0]^^(4 * N.to_nat (k' - k)) *> r) -[tm]->*
  cfgR l (3 * N.to_nat (j' - j) + n) (rg Zf) (tc tE *> r).
Proof.
  induction fuel as [|f IH]; intros Z j k Zf j' k' l n r H; cbn [normG] in H; destruct (okI Z) eqn:K;
    try (injection H as <- <- <-; replace (k - k) with 0 by lia; replace (j - j) with 0 by lia; apply evstep_refl); try discriminate.
  destruct (rnd Z) as [[Z' c] e] eqn:E. destruct c; [discriminate|].
  destruct (normG_val _ _ _ _ _ _ _ H) as (_ & _ & _ & _ & Hk & Hj).
  pose proof (IH _ _ _ _ _ _ l (3 + n)%nat r H) as R2.
  destruct e.
  - replace (4 * N.to_nat (k' - k))%nat with (4 + 4 * N.to_nat (k' - (k + 1)))%nat by lia. rewrite lpow_add, Str_app_assoc.
    pose proof (wround U Z tE l n ([S0]^^(4 * N.to_nat (k' - (k + 1))) *> r) HU (or_introl eq_refl) _ _ _ E) as R1.
    rewrite addLast_false in R1.
    eapply evstep_trans; [apply progress_evstep; exact R1|].
    replace (3 * N.to_nat (j' - j) + n)%nat with (3 * N.to_nat (j' - (j + 1)) + (3 + n))%nat by lia. exact R2.
  - pose proof (wround U Z tE l n ([S0]^^(4 * N.to_nat (k' - k)) *> r) HU (or_introl eq_refl) _ _ _ E) as R1.
    rewrite addLast_false in R1.
    eapply evstep_trans; [apply progress_evstep; exact R1|].
    replace (3 * N.to_nat (j' - j) + n)%nat with (3 * N.to_nat (j' - (j + 1)) + (3 + n))%nat by lia. exact R2.
Qed.
Definition SMALL : N := 256.
Definition adv (P : nat) (Tw : Z) (w : list ps) (G : N) : option (list ps * N) :=
  if G <? SMALL then
    match rndG 200 w G 0 with Some (X, b, _) => Some (X, b) | None => None end
  else
    match normG 6 w 0 0 with
    | Some (Z, _, k) =>
      let G' := G - 4 * k in
      let b := G' mod 4 in
      match candX P (Tw - Z.of_N (4 * k) - Z.of_N (G' - b)) with Some X => Some (X, b) | None => None end
    | None => None
    end.
Lemma ident_m w b l n r : b <= 2 ->
  cfgR l n (rg w) (tc tE *> [S0]^^(N.to_nat b) *> mk6 *> r) = cfgR l n (rg (w ++ [pb b])) (tc tE *> r).
Proof.
  intro H. rewrite (mark_ident (rg w) tE (N.to_nat b) (dgt (N.to_nat b) ++ [T0]) tE l n r eq_refl). f_equal.
  unfold rg. rewrite dg_app, !enc_app.
  destruct (pb_cases b H) as [[-> ->]|[[-> ->]|[-> ->]]]; cbn; rewrite <- ?app_assoc; reflexivity.
Qed.
End TE.
Lemma regET_phi P w : okG w -> length w = P -> enc (fst (phiFN (FE P tE) (idx w))) = rg [] w.
Proof.
  intros Hok Hl. destruct (okG_blk w Hok) as (_ & _ & Hb). rewrite Hl in Hb.
  cbn [phiFN fst]. unfold phiEN. rewrite blkFast_eq, Hb. reflexivity.
Qed.
End lin3e49_te.

Module lin3e50_btrain.
Import lin3r_rules lin3t_round lin3k_phi lin3c3_marker lin3s7_blk lin3e15_psi lin3e49_te.
Local Open Scope N_scope.
Definition Db : list Sym := [S1;S1;S1;S1;S1;S1;S0;S1;S1;S1;S1;S1;S1;S1].
Lemma cells_pbD X b : b <= 2 -> cellsW (X ++ [pb b; pD]) = cellsW X + b + 1.
Proof. intro H. rewrite cellsW_app'. destruct (pb_cases b H) as [[-> ->]|[[-> ->]|[-> ->]]]; cbn; lia. Qed.
Section BT.
Variable U : list nat.
Lemma ident_b w b l n r : b <= 2 ->
  cfgR l n (rg U w) (tc tE *> [S0]^^(N.to_nat b) *> Db *> r) = cfgR l n (rg U (w ++ [pb b; pD])) (tc t1 *> r).
Proof.
  intro H.
  change (Db *> r) with (mk6 *> [S0]^^(N.to_nat 1) *> mk6 *> tc t1 *> r).
  rewrite (ident_m U w b l n _ H).
  rewrite (ident_m U (w ++ [pb b]) 1 l n (tc t1 *> r) ltac:(lia)).
  rewrite <- app_assoc. reflexivity.
Qed.
End BT.
End lin3e50_btrain.

Module lin3e51_vseg.
Import lin3e17_val lin3e48_abse.
Local Open Scope N_scope.
Inductive seg := SG (h : N) | SD (q0 m : nat).
Fixpoint dsegN (q0 m : nat) : list N := match m with O => [] | S m' => 6 * lin3e0_fastphi.LpF (q0 + m') :: dsegN q0 m' end.
Definition exps (s : seg) : list N := match s with SG h => [h] | SD q0 m => dsegN q0 m end.
Fixpoint expand (ss : list seg) : list N := match ss with [] => [] | s :: t => exps s ++ expand t end.
Lemma dtsN_dseg p : dtsN p = dsegN 0 p.
Proof. induction p as [|p IH]; [reflexivity|]. cbn [dtsN dsegN Nat.add]. rewrite IH. reflexivity. Qed.
Lemma six_L j : 6 * lin3e0_fastphi.LpF j + 2 = 2 * 4 ^ N.of_nat (S j).
Proof. rewrite lin3e0_fastphi.LpF_eq. pose proof (lin3e0_fastphi.LpN_q j). lia. Qed.
Lemma six_LZ j : (Z.of_N (6 * lin3e0_fastphi.LpF j) = 8 * 4 ^ Z.of_nat j - 2)%Z.
Proof.
  pose proof (six_L j) as H. apply (f_equal Z.of_N) in H.
  rewrite N2Z.inj_add, !N2Z.inj_mul, N2Z.inj_pow, nat_N_Z in H. change (Z.of_N 2) with 2%Z in H. change (Z.of_N 4) with 4%Z in H.
  rewrite Nat2Z.inj_succ, Z.pow_succ_r in H by lia. lia.
Qed.
Lemma six_mod j : (6 * lin3e0_fastphi.LpF j) mod 4 = 2.
Proof.
  pose proof (six_L j) as H. rewrite Nat2N.inj_succ, N.pow_succ_r' in H.
  assert (P1 : 4 ^ N.of_nat j <> 0) by (apply N.pow_nonzero; lia).
  replace (6 * lin3e0_fastphi.LpF j) with (2 + (2 * 4 ^ N.of_nat j - 1) * 4) by lia.
  rewrite N.Div0.mod_add. reflexivity.
Qed.
Lemma absI_dseg q0 m : forall I,
  (15 * absI I (dsegN q0 m) = 15 * 4 ^ Z.of_nat m * I - 8 * 4 ^ Z.of_nat q0 * (4 ^ Z.of_nat m * 4 ^ Z.of_nat m - 1) + 30 * (4 ^ Z.of_nat m - 1))%Z.
Proof.
  induction m as [|m IH]; intro I; [cbn [dsegN absI]; change (4 ^ Z.of_nat 0)%Z with 1%Z; lia|].
  cbn [dsegN absI]. rewrite IH, six_LZ, Nat2Z.inj_add, Z.pow_add_r, Nat2Z.inj_succ, Z.pow_succ_r by lia.
  set (a := (4 ^ Z.of_nat m)%Z). set (b := (4 ^ Z.of_nat q0)%Z). ring.
Qed.
Definition absIseg (q0 m : nat) (I : Z) : Z :=
  ((15 * 4 ^ Z.of_nat m * I - 8 * 4 ^ Z.of_nat q0 * (4 ^ Z.of_nat m * 4 ^ Z.of_nat m - 1) + 30 * (4 ^ Z.of_nat m - 1)) / 15)%Z.
Lemma absIseg_eq q0 m I : absIseg q0 m I = absI I (dsegN q0 m).
Proof. unfold absIseg. rewrite <- absI_dseg, Z.mul_comm. apply Z.div_mul. lia. Qed.
End lin3e51_vseg.

Module lin3e88_norm.
Import lin3k_phi lin3b1_jump lin3s7_blk lin3s7_cells lin3e15_psi lin3e15_cross lin3e17_any lin3e48_abse.
Definition rw (w : list ps) : list ps := fst (fst (rnd w)).
Fixpoint itw (n : nat) (w : list ps) : list ps := match n with O => w | S k => itw k (rw w) end.
Lemma okGS_complete w : okG w -> exists l sl, okGS w = Some (l, sl).
Proof.
  induction w as [|x v IH]; intro H; [exists 1%N, 0%N; reflexivity|].
  cbn [okG] in H. destruct H as [Hv Hx]. destruct (IH Hv) as (l0 & s0 & E).
  destruct (okGS_ok v l0 s0 E) as (_ & _ & El & Es). cbn [okGS]. rewrite E. unfold okG1.
  destruct x.
  - destruct (N.leb_spec 1 s0); [eauto|lia].
  - eauto.
  - destruct (N.eqb_spec s0 0); [eauto|lia].
  - eauto.
  - eauto.
  - destruct (N.eqb_spec s0 0); [eauto|lia].
Qed.
Lemma okI_complete w : okG w -> (1 <= idx w)%N -> okI w = true.
Proof.
  intros H H1. destruct (okGS_complete w H) as (l & sl & E). unfold okI. rewrite E.
  destruct (okGS_ok w l sl E) as (_ & _ & _ & Es). apply N.leb_le. lia.
Qed.
Lemma rnd_okG v : okG v -> exists e,
  rnd v = (blkN (length v) (if (idx v =? 0)%N then LpN (length v) - 1 else idx v - 1)%N, (idx v =? 0)%N, e).
Proof.
  intro Hv. destruct (okG_blk v Hv) as (Hf & Hlt & Hb).
  set (p := length v) in *. set (rho := N.to_nat (idx v)).
  assert (Hr : rho < Lp p) by (unfold rho; rewrite LpN_eq in Hlt; lia).
  destruct (rnd_blk p rho Hr) as [e E]. exists e.
  rewrite <- (N2Nat.id (idx v)) in Hb. fold rho in Hb. rewrite blkN_eq in Hb. rewrite Hb in E. rewrite E.
  unfold predw. pose proof (Lp_pos p) as HL.
  destruct (Nat.eqb_spec rho 0) as [E0|E0]; destruct (N.eqb_spec (idx v) 0) as [E1|E1]; try (unfold rho in *; lia).
  - rewrite <- blkN_eq. repeat f_equal. rewrite LpN_eq. lia.
  - rewrite <- blkN_eq. repeat f_equal. unfold rho. lia.
Qed.
Theorem okG_rnd1 x v : okG v -> okG (rw (x :: v)).
Proof.
  intro Hv. unfold rw. destruct (ps_eq_dec x pBp) as [->|Hx].
  { cbn. split; [exact Hv|exact I]. }
  rewrite (rnd_cons x v Hx). cbn [fst]. destruct (rnd_okG v Hv) as [e E]. rewrite E. cbn [fst snd].
  destruct (okG_blk v Hv) as (Hf & Hlt & Hb). pose proof (LpN_pos (length v)) as HL.
  set (r' := (if (idx v =? 0)%N then (LpN (length v) - 1)%N else (idx v - 1)%N)).
  assert (Hr' : (r' < LpN (length v))%N) by (unfold r'; destruct (N.eqb_spec (idx v) 0); lia).
  cbn [okG]. split; [apply blk_okG; exact Hr'|]. rewrite blkN_length, (idx_blkN _ _ Hr').
  unfold r'. destruct (N.eqb_spec (idx v) 0); destruct x; cbn [pre pinc]; try congruence; try exact I; lia.
Qed.
Lemma rw_length w : length (rw w) = length w.
Proof. unfold rw, rnd. apply lin3c1_entry.rndc_len. Qed.
Lemma itw_length n : forall w, length (itw n w) = length w.
Proof. induction n as [|n IH]; intro w; [reflexivity|]. cbn [itw]. rewrite IH. apply rw_length. Qed.
Theorem okG_rw w : okG w -> okG (rw w).
Proof. destruct w as [|x v]; [intros _; exact I|]. cbn [okG]. intros [Hv _]. apply okG_rnd1. exact Hv. Qed.
Lemma okG_itw n : forall w, okG w -> okG (itw n w).
Proof. induction n as [|n IH]; intros w H; [exact H|]. cbn [itw]. apply IH, okG_rw, H. Qed.
Lemma rndc_app u t cin : ~ In pBp u ->
  rndc cin (u ++ t) = let '(t', c, e) := rndc cin t in let '(u1, c1, _) := rndc c u in (u1 ++ t', c1, e).
Proof.
  induction u as [|x u IH]; intro Hb.
  - cbn [app rndc]. destruct (rndc cin t) as [[t' c] e]. reflexivity.
  - assert (Hx : x <> pBp) by (intro; apply Hb; left; congruence).
    assert (Hb' : ~ In pBp u) by (intro; apply Hb; right; assumption).
    cbn [app]. destruct x; try congruence; cbn [rndc]; rewrite (IH Hb');
      destruct (rndc cin t) as [[t' c] e]; destruct (rndc c u) as [[u1 c1] e1]; reflexivity.
Qed.
Lemma nfrz_len w : (N.to_nat (nfrz w) <= length w)%nat.
Proof. induction w as [|x v IH]; [cbn; lia|]. cbn [nfrz length]. destruct (nfz x); lia. Qed.
Lemma nfrz_rw w : (nfrz (rw w) <= nfrz w + 1)%N.
Proof.
  unfold rw. destruct (rnd w) as [[w' c] e] eqn:E. cbn [fst].
  destruct (rnd_law w w' c e E) as (_ & _ & [(-> & Hb & _) | (-> & EF & _)]).
  - destruct (rndc_law w true w' c true Hb E) as (_ & _ & _ & HF & _). cbn [b2n] in HF. lia.
  - lia.
Qed.
Lemma reach m : forall u s, okG s -> (2 * length u + N.to_nat (nfrz (u ++ s)) <= m)%nat ->
  exists n, (n <= m)%nat /\ okG (itw n (u ++ s)).
Proof.
  induction m as [|m IH]; intros u s Hs Hm.
  - destruct u; [|cbn [length] in Hm; lia]. exists O. split; [lia|exact Hs].
  - destruct u as [|y u'] eqn:EU; [exists O; split; [lia|exact Hs]|]. rewrite <- EU in *.
    assert (Hne : u <> []) by (subst u; discriminate). clear EU y u'.
    destruct (bfree_or_split u) as [Hb | (a & b & -> & Ha)].
    + destruct (exists_last Hne) as (u0 & x & ->).
      assert (Hb0 : ~ In pBp u0) by (intro; apply Hb, in_or_app; left; assumption).
      assert (ER : rw ((u0 ++ [x]) ++ s) = fst (fst (rndc (snd (fst (rnd (x :: s)))) u0)) ++ rw (x :: s)).
      { rewrite <- app_assoc. cbn [app]. unfold rw at 1, rnd at 1. rewrite (rndc_app u0 (x :: s) true Hb0).
        unfold rw. fold (rnd (x :: s)). destruct (rnd (x :: s)) as [[t' c] e]. cbn [fst snd].
        destruct (rndc c u0) as [[u1 c1] e1]. reflexivity. }
      set (u1 := fst (fst (rndc (snd (fst (rnd (x :: s)))) u0))) in ER.
      assert (L1 : length u1 = length u0) by apply lin3c1_entry.rndc_len.
      pose proof (nfrz_rw ((u0 ++ [x]) ++ s)) as HF. rewrite ER in HF.
      rewrite length_app in Hm. cbn [length] in Hm.
      destruct (IH u1 (rw (x :: s)) (okG_rnd1 x s Hs) ltac:(lia)) as (n & Hn & Hok).
      exists (S n). split; [lia|]. cbn [itw]. rewrite ER. exact Hok.
    + assert (ER : rw ((a ++ pBp :: b) ++ s) = (fst (fst (rndc false a)) ++ pC :: b) ++ s).
      { rewrite <- !app_assoc. cbn [app]. unfold rw, rnd. rewrite (rndc_split a (b ++ s) true Ha).
        destruct (rndc false a) as [[a1 c1] e1]. reflexivity. }
      set (a1 := fst (fst (rndc false a))) in ER.
      assert (L1 : length a1 = length a) by apply lin3c1_entry.rndc_len.
      assert (HF : (nfrz (rw ((a ++ pBp :: b) ++ s)) < nfrz ((a ++ pBp :: b) ++ s))%N).
      { unfold rw. destruct (rnd ((a ++ pBp :: b) ++ s)) as [[w' c] e] eqn:E. cbn [fst].
        destruct (rnd_law _ w' c e E) as (_ & _ & [(-> & Hb & _) | (-> & EF & _)]); [|lia].
        exfalso. apply Hb. apply in_or_app. left. apply in_or_app. right. left. reflexivity. }
      rewrite ER in HF. rewrite !length_app in Hm. cbn [length] in Hm.
      destruct (IH (a1 ++ pC :: b) s Hs) as (n & Hn & Hok).
      { rewrite length_app. cbn [length]. lia. }
      exists (S n). split; [lia|]. cbn [itw]. rewrite ER. exact Hok.
Qed.
Theorem reachG w : exists n, (n <= 2 * length w + N.to_nat (nfrz w))%nat /\ (n <= 3 * length w)%nat /\ okG (itw n w).
Proof.
  destruct (reach (2 * length w + N.to_nat (nfrz w)) w [] I) as (n & Hn & Hok).
  { rewrite app_nil_r. lia. }
  rewrite app_nil_r in Hok. exists n. pose proof (nfrz_len w). split; [exact Hn|]. split; [lia|exact Hok].
Qed.
Lemma itw_add a : forall b w, itw (a + b) w = itw b (itw a w).
Proof. induction a as [|a IH]; intros b w; [reflexivity|]. cbn [Nat.add itw]. apply IH. Qed.
Corollary reach_ge w n : (3 * length w <= n)%nat -> okG (itw n w).
Proof.
  intro H. destruct (reachG w) as (k & _ & Hk & Hok).
  replace n with (k + (n - k))%nat by lia. rewrite itw_add. apply okG_itw. exact Hok.
Qed.
End lin3e88_norm.
