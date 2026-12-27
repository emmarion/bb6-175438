From L3 Require Import b2_to_e25_far2 c0_to_c0_closure c3_to_d28_climb d40_to_r20_jumpc e17_to_e19_step.
From BusyCoq Require BB62 Helper TM.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require lin3r_rules lin3k_phi lin3b1_jump lin3s7_blk lin3e15_psi lin3e15_cross.
Import lin3r_rules lin3t_round lin3k_phi lin3b1_jump lin3c3_marker lin3d25_train lin3r20_round lin3r20_jumpc lin3s7_blk lin3e15_psi lin3e15_cross
 lin3e17_word.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
Local Open Scope N_scope.
Inductive Land (P : nat) (T : Z) : list ps -> Prop :=
  | LGen u y : NF u -> nfz y = true -> okG (u ++ [y]) -> length (u ++ [y]) = P -> Ev (u ++ [y]) = T ->
               Land P T (u ++ [pinc y; pB])
  | LEnt u : NF u -> okG (u ++ [pB; pDp]) -> length (u ++ [pB; pDp]) = P -> Ev (u ++ [pB; pDp]) = T ->
             Land P T (u ++ [pC; pB; pB]).
Lemma idx_ge1_cons x v : nfz x = true -> okG (x :: v) -> 1 <= idx (x :: v).
Proof.
  intros Hx Hok. cbn [okG] in Hok. rewrite (idx_cons x v Hx (okG_fex v (proj1 Hok))).
  pose proof (LpN_pos (length v)). destruct x; cbn in Hx; try discriminate; cbn [offp]; lia.
Qed.
Lemma Land_props P T Z : (2 <= P)%nat -> Land P T Z ->
  okG Z /\ length Z = S P /\ 1 <= idx Z /\ Ev Z = (4 * T - 8)%Z.
Proof.
  intros HP [u y Hu Hy Hok Hl HE | u Hu Hok Hl HE].
  - destruct (okG_gen u y Hu Hy Hok) as [K1 K2]. rewrite Hl in K2.
    split; [exact K1|]. split; [exact K2|]. split; [|rewrite (Ev_gen u y Hu Hy), HE; reflexivity].
    destruct u as [|x u]; [cbn in Hl; lia|]. inversion Hu as [|? ? Hx Hu']; subst.
    exact (idx_ge1_cons x _ Hx K1).
  - destruct (okG_ent u Hu Hok) as [K1 K2]. rewrite Hl in K2.
    split; [exact K1|]. split; [exact K2|]. split; [|rewrite (Ev_ent u Hu), HE; reflexivity].
    pose proof (idx_app_ge u [pC; pB; pB] Hu) as Hi.
    assert (E : idx [pC; pB; pB] = 38) by reflexivity. lia.
Qed.
Theorem mark P hb w Z G (h : nat) l n rr : okG w -> length w = P -> (2 <= P)%nat -> 1 <= idx w ->
  6 <= G -> (4 <= h)%nat -> Land P (Ev w - Z.of_N (G - 2)) Z ->
  exists n', N.of_nat n' + cellsW Z = N.of_nat n + cellsW w + G + 4 /\
    cfgR l n (reg hb w) (tc t1 *> [S0]^^(N.to_nat G) *> mk6 *> [S0]^^h *> rr) -[tm]->+
    cfgR l n' (reg hb Z) (tc t1 *> [S0]^^(h - 4) *> rr).
Proof.
  intros Hw Lw HP H1 HG Hh HL.
  assert (I3 := idx3 w (okG_fex w Hw)). rewrite Lw in I3.
  destruct HL as [u y Hu Hy Hok Hl HE | u Hu Hok Hl HE].
  - set (X := u ++ [y]) in *.
    assert (H1X : 1 <= idx X).
    { pose proof (idx_app_ge u [y] Hu) as Hi. fold X in Hi.
      assert (1 <= idx [y]) by (destruct y; cbn in Hy; try discriminate; vm_compute; discriminate). lia. }
    destruct (wjump P hb w X (G - 2) G l n (mk6 *> [S0]^^(N.to_nat (N.of_nat h)) *> rr) Hw Hok Lw Hl H1 H1X
                ltac:(lia) ltac:(lia) ltac:(lia)) as [Hle Rj].
    replace (G - (G - 2)) with 2 in Rj by lia.
    pose proof (cont_gen hb u y (N.of_nat h) l (3 * N.to_nat (idx w - idx X) + n) rr Hu Hy ltac:(lia)) as Rc.
    fold X in Rc.
    assert (I3X := idx3 X (okG_fex X Hok)). rewrite Hl in I3X.
    exists (3 + (3 * N.to_nat (idx w - idx X) + n))%nat. split.
    + rewrite (cells_gen u y Hy). fold X. lia.
    + rewrite Nat2N.id in Rj, Rc. replace (N.to_nat (N.of_nat h - 4)) with (h - 4)%nat in Rc by lia.
      eapply evstep_progress_trans; [exact Rj|]. exact Rc.
  - set (X := u ++ [pB; pDp]) in *.
    assert (H1X : 1 <= idx X).
    { pose proof (idx_app_ge u [pB; pDp] Hu) as Hi. fold X in Hi.
      assert (E : idx [pB; pDp] = 12) by reflexivity. lia. }
    destruct (wjump P hb w X (G - 2) G l n (mk6 *> [S0]^^(N.to_nat (N.of_nat h)) *> rr) Hw Hok Lw Hl H1 H1X
                ltac:(lia) ltac:(lia) ltac:(lia)) as [Hle Rj].
    replace (G - (G - 2)) with 2 in Rj by lia.
    pose proof (cont_ent hb u (N.of_nat h) l (3 * N.to_nat (idx w - idx X) + n) rr Hu ltac:(lia)) as Rc.
    fold X in Rc.
    assert (I3X := idx3 X (okG_fex X Hok)). rewrite Hl in I3X.
    exists (6 + (3 * N.to_nat (idx w - idx X) + n))%nat. split.
    + rewrite (cells_ent u). fold X. lia.
    + rewrite Nat2N.id in Rj, Rc. replace (N.to_nat (N.of_nat h - 4)) with (h - 4)%nat in Rc by lia.
      eapply evstep_progress_trans; [exact Rj|]. exact Rc.
Qed.
Inductive Abs : nat -> list ps -> N -> list N -> list ps -> N -> Prop :=
  | Abs0 P w G : Abs P w G [] w G
  | AbsS P w G h hs Z Zf Gf : 6 <= G -> 4 <= h -> Land P (Ev w - Z.of_N (G - 2)) Z ->
      Abs (S P) Z (h - 4) hs Zf Gf -> Abs P w G (h :: hs) Zf Gf.
Fixpoint absT (T : Z) (G : N) (hs : list N) : Z :=
  match hs with [] => T | h :: hs' => absT (4 * (T - Z.of_N (G - 2)) - 8) (h - 4) hs' end.
Fixpoint absQ (G : N) (hs : list N) : N :=
  match hs with [] => 0 | h :: hs' => G + 4 + absQ (h - 4) hs' end.
Theorem abs_run P w G hs Zf Gf : Abs P w G hs Zf Gf -> forall hb l n rr,
  okG w -> length w = P -> (2 <= P)%nat -> 1 <= idx w ->
  okG Zf /\ length Zf = (P + length hs)%nat /\ 1 <= idx Zf /\ Ev Zf = absT (Ev w) G hs /\
  exists n', N.of_nat n' + cellsW Zf = N.of_nat n + cellsW w + absQ G hs /\
    cfgR l n (reg hb w) (tc t1 *> [S0]^^(N.to_nat G) *> trainR (map N.to_nat hs) rr) -[tm]->*
    cfgR l n' (reg hb Zf) (tc t1 *> [S0]^^(N.to_nat Gf) *> rr).
Proof.
  induction 1 as [P w G | P w G h hs Z Zf Gf HG Hh HL HA IH]; intros hb l n rr Hw Lw HP H1.
  - split; [exact Hw|]. split; [cbn [length]; lia|]. split; [exact H1|]. split; [reflexivity|].
    exists n. split; [cbn [absQ]; lia|]. apply evstep_refl.
  - destruct (Land_props P _ Z HP HL) as (KZ & LZ & IZ & EZ).
    destruct (mark P hb w Z G (N.to_nat h) l n (trainR (map N.to_nat hs) rr) Hw Lw HP H1 HG ltac:(lia) HL) as (n1 & Q1 & R1).
    destruct (IH hb l n1 rr KZ LZ ltac:(lia) IZ) as (K & L & I & E & n2 & Q2 & R2).
    split; [exact K|]. split; [cbn [length]; lia|]. split; [exact I|].
    split; [cbn [absT]; rewrite E, EZ; reflexivity|].
    exists n2. split; [cbn [absQ]; lia|].
    cbn [map trainR]. eapply evstep_trans; [apply progress_evstep; exact R1|].
    replace (N.to_nat h - 4)%nat with (N.to_nat (h - 4)) by lia. exact R2.
Qed.
Definition isBb (x : ps) : bool := match x with pB => true | _ => false end.
Definition tchk (P : nat) (T : Z) : bool :=
  ((0 <=? T)%Z && (Z.to_N T mod 4 =? 0) && (Z.to_N T <? 4 ^ N.of_nat (S P)))%bool.
Fixpoint lowU (h : nat) (T : N) (acc : list ps) : list ps :=
  match h with O => acc | S h' => lowU h' (T / 4) (pairOf (T mod 4) :: acc) end.
Lemma div4_pow T k : (4 * T) / 4 ^ N.of_nat (S k) = T / 4 ^ N.of_nat k.
Proof.
  rewrite Nat2N.inj_succ, N.pow_succ_r'. apply N.div_mul_cancel_l; [|lia]. apply N.pow_nonzero. lia.
Qed.
Lemma lowW_snoc h : forall T, lowW (4 * T) (S h) = lowW (4 * (T / 4)) h ++ [pairOf (T mod 4)].
Proof.
  induction h as [|h IH]; intro T.
  - cbn [lowW app]. rewrite (div4_pow T 0). cbn. rewrite N.div_1_r. reflexivity.
  - change (lowW (4 * T) (S (S h))) with (pairOf ((4 * T / 4 ^ N.of_nat (S (S h))) mod 4) :: lowW (4 * T) (S h)).
    rewrite IH. change (lowW (4 * (T / 4)) (S h)) with
      (pairOf ((4 * (T / 4) / 4 ^ N.of_nat (S h)) mod 4) :: lowW (4 * (T / 4)) h).
    cbn [app]. f_equal. rewrite !div4_pow. rewrite N.div_div by (try lia; apply N.pow_nonzero; lia).
    rewrite (Nat2N.inj_succ h), N.pow_succ_r'. reflexivity.
Qed.
Lemma lowU_spec h : forall T acc, lowU h T acc = lowW (4 * T) h ++ acc.
Proof.
  induction h as [|h IH]; intros T acc; [reflexivity|].
  cbn [lowU]. rewrite IH, lowW_snoc, <- app_assoc. reflexivity.
Qed.
Lemma lowW_div4 h : forall T, lowW T h = lowW (4 * (T / 4)) h.
Proof.
  induction h as [|h IH]; intro T; [reflexivity|]. cbn [lowW]. rewrite <- IH. f_equal. f_equal.
  rewrite div4_pow. rewrite Nat2N.inj_succ, N.pow_succ_r', N.div_div by (try lia; apply N.pow_nonzero; lia).
  reflexivity.
Qed.
Lemma lowW_fast T h : lowU h (T / 4) [] = lowW T h.
Proof. rewrite lowU_spec, app_nil_r. symmetry. apply lowW_div4. Qed.
Definition landF (P : nat) (T : Z) : option (list ps) :=
  let W := lowU P (Z.to_N T / 4) [] in
  if (tchk P T && isS (okGS W))%bool then Some (removelast W ++ [pinc (lastP W); pB])
  else
    let W4 := lowU P (Z.to_N (T + 4) / 4) [] in
    let u2 := removelast W4 in let u := removelast u2 in
    if (tchk P (T + 4) && isDb (lastP W4) && isBb (lastP u2) && isS (okGS (u ++ [pB; pDp])))%bool
    then Some (u ++ [pC; pB; pB]) else None.
Lemma Ev_NF w : NF w -> Ev w = Z.of_N (Tv w).
Proof.
  intro H. unfold Ev. rewrite (nfrz_NF w H). pose proof (fex_app w [] H) as E. rewrite app_nil_r in E. rewrite E.
  cbn [fex]. lia.
Qed.
Lemma tchk_Tv P T : tchk P T = true -> Z.of_N (Tv (lowW (Z.to_N T) P)) = T.
Proof.
  unfold tchk. intro H. apply andb_prop in H as [H H3]. apply andb_prop in H as [H1 H2].
  apply Z.leb_le in H1. apply N.eqb_eq in H2. apply N.ltb_lt in H3.
  pose proof (Tv_lowW (Z.to_N T) P) as E. rewrite H2, (N.mod_small _ _ H3) in E. lia.
Qed.
Theorem landF_ok P T Z : (2 <= P)%nat -> landF P T = Some Z -> Land P T Z.
Proof.
  intros HP. unfold landF. cbv zeta. rewrite !lowW_fast.
  set (W := lowW (Z.to_N T) P). set (W4 := lowW (Z.to_N (T + 4)) P).
  destruct (tchk P T && isS (okGS W))%bool eqn:E1.
  - intro E. injection E as <-. apply andb_prop in E1 as [Ht Hk].
    assert (LW : length W = P) by apply lowW_length.
    assert (HWne : W <> []) by (intro E; rewrite E in LW; cbn in LW; lia).
    pose proof (last_split W HWne) as ES. pose proof (NF_lowW (Z.to_N T) P) as HN. fold W in HN.
    rewrite ES in HN. apply NF_app in HN as [Hu Hy]. apply Forall_inv in Hy. rename Hy into Hy'.
    pose proof (isS_okG W Hk) as Hok.
    assert (EvW : Ev W = T) by (rewrite (Ev_NF W (NF_lowW _ _)); exact (tchk_Tv P T Ht)).
    rewrite ES in Hok, LW, EvW. exact (LGen P T _ _ Hu Hy' Hok LW EvW).
  - destruct (tchk P (T + 4) && isDb (lastP W4) && isBb (lastP (removelast W4)) &&
              isS (okGS (removelast (removelast W4) ++ [pB; pDp])))%bool eqn:E2; [|discriminate].
    intro E. injection E as <-.
    apply andb_prop in E2 as [E2 Hk]. apply andb_prop in E2 as [E2 HB]. apply andb_prop in E2 as [Ht HD].
    assert (LW : length W4 = P) by apply lowW_length.
    assert (HWne : W4 <> []) by (intro E; rewrite E in LW; cbn in LW; lia).
    pose proof (last_split W4 HWne) as ES.
    assert (EL : lastP W4 = pD) by (destruct (lastP W4); cbn in HD; try discriminate; reflexivity).
    rewrite EL in ES.
    set (u2 := removelast W4) in *.
    assert (Lu2 : length u2 = (P - 1)%nat).
    { rewrite ES in LW. rewrite length_app in LW. cbn [length] in LW. lia. }
    assert (Hu2ne : u2 <> []) by (intro E; rewrite E in Lu2; cbn in Lu2; lia).
    pose proof (last_split u2 Hu2ne) as ES2.
    assert (EL2 : lastP u2 = pB) by (destruct (lastP u2); cbn in HB; try discriminate; reflexivity).
    rewrite EL2 in ES2.
    set (u := removelast u2) in *.
    pose proof (NF_lowW (Z.to_N (T + 4)) P) as HN. fold W4 in HN. rewrite ES in HN.
    apply NF_app in HN as [Hu2 _]. assert (Hu2' := Hu2). rewrite ES2 in Hu2'. apply NF_app in Hu2' as [Hu _].
    pose proof (isS_okG _ Hk) as Hok.
    assert (EX : u ++ [pB; pDp] = u2 ++ [pDp]) by (rewrite ES2, <- app_assoc; reflexivity).
    assert (LX : length (u ++ [pB; pDp]) = P).
    { rewrite EX, length_app. cbn [length]. lia. }
    assert (EvX : Ev (u ++ [pB; pDp]) = T).
    { rewrite EX. unfold Ev. rewrite (Tv_setLast u2), <- ES, (nfrz_Dp u2 Hu2), (fex_app u2 [pDp] Hu2).
      pose proof (tchk_Tv P (T + 4) Ht) as E. fold W4 in E. cbn [fex nfz length LpN]. lia. }
    exact (LEnt P T u Hu Hok LX EvX).
Qed.
Fixpoint absF (P : nat) (T : Z) (w : list ps) (G : N) (hs : list N) : option (list ps * N) :=
  match hs with
  | [] => Some (w, G)
  | h :: hs' =>
    if ((6 <=? G) && (4 <=? h))%bool then
      match landF P (T - Z.of_N (G - 2)) with
      | Some Z => absF (S P) (4 * (T - Z.of_N (G - 2)) - 8) Z (h - 4) hs'
      | None => None
      end
    else None
  end.
Theorem absF_ok hs : forall P w G Zf Gf, (2 <= P)%nat -> absF P (Ev w) w G hs = Some (Zf, Gf) -> Abs P w G hs Zf Gf.
Proof.
  induction hs as [|h hs IH]; intros P w G Zf Gf HP E.
  - cbn in E. injection E as <- <-. constructor.
  - cbn [absF] in E. destruct ((6 <=? G) && (4 <=? h))%bool eqn:Eb; [|discriminate].
    apply andb_prop in Eb as [HG Hh]. apply N.leb_le in HG. apply N.leb_le in Hh.
    destruct (landF P (Ev w - Z.of_N (G - 2))) as [Z|] eqn:EL; [|discriminate].
    pose proof (landF_ok P _ Z HP EL) as HL.
    destruct (Land_props P _ Z HP HL) as (_ & _ & _ & EZ).
    rewrite <- EZ in E. exact (AbsS P w G h hs Z Zf Gf HG Hh HL (IH (S P) Z _ Zf Gf ltac:(lia) E)).
Qed.
Theorem e17_absorb P w G hs Zf Gf hb l n rr : (2 <= P)%nat -> okG w -> length w = P -> 1 <= idx w ->
  absF P (Ev w) w G hs = Some (Zf, Gf) ->
  okG Zf /\ length Zf = (P + length hs)%nat /\ 1 <= idx Zf /\ Ev Zf = absT (Ev w) G hs /\
  exists n', N.of_nat n' + cellsW Zf = N.of_nat n + cellsW w + absQ G hs /\
    cfgR l n (reg hb w) (tc t1 *> [S0]^^(N.to_nat G) *> trainR (map N.to_nat hs) rr) -[tm]->*
    cfgR l n' (reg hb Zf) (tc t1 *> [S0]^^(N.to_nat Gf) *> rr).
Proof.
  intros HP Hw Lw H1 E. exact (abs_run P w G hs Zf Gf (absF_ok hs P w G Zf Gf HP E) hb l n rr Hw Lw HP H1).
Qed.
