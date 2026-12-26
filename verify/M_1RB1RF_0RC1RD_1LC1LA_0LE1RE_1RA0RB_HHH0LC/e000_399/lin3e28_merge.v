From L3 Require lin3e0_fastphi.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3k_phi lin3b1_jump lin3r14_win lin3r20_round lin3r20_jumpc lin3s7_blk lin3e9_unit lin3e15_psi lin3e15_cross lin3e16_turn lin3e17_abs lin3e17_val lin3e17_valb lin3e19_step lin3e19_can lin3e22_climb lin3e22_aend lin3e27_merge lin3e28_crit lin3e28_cert.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
Local Open Scope N_scope.
Lemma okGS_complete w : okG w -> exists l sl, okGS w = Some (l, sl).
Proof.
  induction w as [|x v IH]; intro H; [exists 1, 0; reflexivity|].
  cbn [okG] in H. destruct H as [Hv Hx]. destruct (IH Hv) as (l0 & s0 & E0).
  destruct (okGS_ok _ _ _ E0) as (_ & _ & El & Es).
  cbn [okGS]. rewrite E0. cbn [okG1].
  destruct x.
  - assert (E : (1 <=? s0) = true) by (apply N.leb_le; lia). rewrite E. eexists _, _. reflexivity.
  - eexists _, _. reflexivity.
  - assert (E : (s0 =? 0) = true) by (apply N.eqb_eq; lia). rewrite E. eexists _, _. reflexivity.
  - eexists _, _. reflexivity.
  - eexists _, _. reflexivity.
  - assert (E : (s0 =? 0) = true) by (apply N.eqb_eq; lia). rewrite E. eexists _, _. reflexivity.
Qed.
Lemma isS_complete w : okG w -> isS (okGS w) = true.
Proof. intro H. destruct (okGS_complete w H) as (l & sl & E). rewrite E. reflexivity. Qed.
Lemma okGS_snocA U : okGS (U ++ [pA]) = None.
Proof. induction U as [|x U IH]; [reflexivity|]. cbn [app okGS]. rewrite IH. reflexivity. Qed.
Lemma tchk_N P T : T mod 4 = 0 -> T < p4 (S P) -> tchk P (Z.of_N T) = true.
Proof.
  intros H4 Hlt. unfold tchk. rewrite N2Z.id.
  apply andb_true_intro; split; [apply andb_true_intro; split|]; [apply Z.leb_le; lia | apply N.eqb_eq; exact H4 | apply N.ltb_lt; exact Hlt].
Qed.
Lemma landF_gen P T : T mod 4 = 0 -> T < p4 (S P) -> okW (lowW T P) ->
  landF P (Z.of_N T) = Some (exitW (lowW T P)).
Proof.
  intros H4 Hlt Hok. unfold landF. cbv zeta. rewrite !lowW_fast, N2Z.id.
  rewrite (tchk_N P T H4 Hlt), (isS_complete _ (okW_okG _ Hok)). reflexivity.
Qed.
Lemma pairOf_D d : d < 4 -> pairOf d = pD -> d = 0.
Proof.
  intros Hd. unfold pairOf. destruct (N.eqb_spec d 0); [auto|]. destruct (N.eqb_spec d 1); [discriminate|].
  destruct (N.eqb_spec d 2); discriminate.
Qed.
Lemma landF_ent P T u : (2 <= P)%nat -> T mod 4 = 0 -> T + 4 < p4 (S P) -> lowW (T + 4) P = u ++ [pB; pD] ->
  okG (u ++ [pB; pDp]) -> landF P (Z.of_N T) = Some (u ++ [pC; pB; pB]).
Proof.
  intros HP H4 Hlt EW Hok. unfold landF. cbv zeta. rewrite !lowW_fast.
  replace (Z.of_N T + 4)%Z with (Z.of_N (T + 4)) by lia. rewrite !N2Z.id.
  assert (EA : okGS (lowW T P) = None).
  { pose proof (lowW_split T (P - 1) 1) as S1. replace (P - 1 + 1)%nat with P in S1 by lia.
    pose proof (lowW_split (T + 4) (P - 1) 1) as S4. replace (P - 1 + 1)%nat with P in S4 by lia.
    rewrite EW in S4. replace (u ++ [pB; pD]) with ((u ++ [pB]) ++ [pD]) in S4 by (rewrite <- app_assoc; reflexivity).
    cbn [lowW] in S1, S4. change (4 ^ N.of_nat 1) with 4 in S1, S4.
    apply app_inj_tail in S4 as [_ ED]. symmetry in ED.
    apply pairOf_D in ED; [|apply N.mod_lt; lia].
    assert (E3 : (T / 4) mod 4 = 3).
    { pose proof (N.div_mod T 4 ltac:(lia)) as D. rewrite H4, N.add_0_r in D.
      assert (E : (T + 4) / 4 = T / 4 + 1).
      { rewrite D at 1. replace (4 * (T / 4) + 4) with ((T / 4 + 1) * 4) by lia. apply N.div_mul. lia. }
      rewrite E in ED. pose proof (N.div_mod (T / 4) 4 ltac:(lia)) as D2. pose proof (N.mod_lt (T / 4) 4 ltac:(lia)) as L2.
      pose proof (N.div_mod (T / 4 + 1) 4 ltac:(lia)) as D3. rewrite ED, N.add_0_r in D3. (clear - D D2 D3 ED H4 HP L2; lia). }
    rewrite E3 in S1. change (pairOf 3) with pA in S1. rewrite S1. apply okGS_snocA. }
  rewrite EA. cbn [isS]. rewrite andb_false_r.
  assert (H44 : (T + 4) mod 4 = 0).
  { rewrite <- N.Div0.add_mod_idemp_l, H4. reflexivity. }
  rewrite (tchk_N P (T + 4) H44 Hlt), EW.
  replace (u ++ [pB; pD]) with ((u ++ [pB]) ++ [pD]) by (rewrite <- app_assoc; reflexivity).
  rewrite lastP_app, removelast_last, lastP_app, removelast_last.
  rewrite (isS_complete _ Hok). reflexivity.
Qed.
Lemma absF_CL n : forall M T w G (Tz : Z), (1 <= n)%nat -> 6 <= G ->
  (Tz - Z.of_N (G - 2) = Z.of_N T)%Z -> CL n M T -> absF M Tz w G (dtsN n) = Some (ZF n M T, 2).
Proof.
  induction n as [|n IH]; intros M T w G Tz Hn HG ET HC; [lia|].
  cbn [dtsN]. rewrite lin3e0_fastphi.LpF_eq. cbn [CL] in HC. destruct HC as (H4 & Hlt & Hok & HC).
  pose proof (LpN_pos n) as HLp.
  cbn [absF].
  assert (B : ((6 <=? G) && (4 <=? 6 * LpN n))%bool = true)
    by (apply andb_true_intro; split; apply N.leb_le; lia).
  rewrite B, ET, (landF_gen M T H4 Hlt Hok).
  destruct n as [|n].
  - cbn [dtsN ZF absF]. reflexivity.
  - destruct HC as [Hge HC].
    change (ZF (S (S n)) M T) with (ZF (S n) (S M) (4 * T - 2 * p4 (S (S n)))).
    apply IH; [lia | pose proof (LpN_S n); pose proof (LpN_pos n); lia | | exact HC].
    pose proof (six_LpN (S n)) as E6. lia.
Qed.
Lemma NF_nfb w : NF w -> nfb w = true.
Proof. induction 1 as [|x v Hx _ IH]; [reflexivity|]. cbn [nfb]. rewrite Hx, IH. reflexivity. Qed.
Lemma splitB_app u : NF u -> splitB (u ++ [pB; pDp; pB]) = Some u.
Proof.
  intro Hu. unfold splitB. rewrite rev_app_distr. cbn [rev app]. rewrite rev_involutive, (NF_nfb u Hu). reflexivity.
Qed.
Theorem mergeB_ex p k0 jw s n (dl : N) Z0 :
  let q := S p in
  let hb := LpN q <? s in
  let rho := if hb then s - LpN q - 1 else s - 1 in
  let T0 := 2 * p4 (S p) - dl in
  let x := p4 p - dl in
  (2 <= k0)%nat -> (k0 <= jw)%nat -> (2 * k0 + jw <= p)%nat -> 4 * N.of_nat (2 * p + 1) + 7 <= p4 k0 ->
  1 <= rho -> rho < LpN q ->
  (Ev (blkN q rho) - Z.of_N (6 * LpN p - 6) = Z.of_N T0)%Z ->
  dl mod 4 = 0 -> dl <= p4 p ->
  landF q (Z.of_N T0) = Some Z0 ->
  (x / p4 jw) mod 4 <> 3 -> okW (lowW (4 * x) (jw + 1)) ->
  exists PE rhoE nE, mergeB q s n (6 * LpN p - 4) (dtsN p) = Some (PE, rhoE, nE).
Proof.
  intros q hb rho T0 x Hk0 Hkj Hp Hsz Hr1 Hr2 ET Hd4 Hdl EL0 Hdj Hwj.
  assert (Hp6 : (6 <= p)%nat) by lia.
  set (w := blkN q rho) in *.
  assert (Hw : okG w) by (apply blk_okG; exact Hr2).
  assert (Lw : length w = q) by apply blkN_length.
  assert (Iw : idx w = rho) by (apply idx_blkN; exact Hr2).
  pose proof (LpN_pos p) as HLp. pose proof (p4_pos p) as Hpp.
  assert (Epq : p4 (S p) = 4 * p4 p) by apply pow4_S.
  assert (Epm : p4 p = 4 * p4 (p - 1)).
  { replace p with (S (p - 1)) at 1 by lia. apply pow4_S. }
  pose proof (p4_pos (p - 1)) as Hpm.
  set (T1 := 4 * T0 - 2 * p4 p).
  assert (Hx4 : x mod 4 = 0).
  { unfold x. pose proof (N.div_mod dl 4 ltac:(lia)) as D. rewrite Hd4, N.add_0_r in D. rewrite Epm, D.
    apply sub_mod4. rewrite Epm in Hdl. (clear - D Epm Epq Hd4 Hdj Hdl Hp6 T0 x; lia). }
  assert (HS : Stage p x 1 (p - 1) (S q) T1 6).
  { unfold Stage. split; [(clear - Epm Epq Hd4 Hdj Hdl Hp6 Hx4 T0 x; lia)|]. split; [unfold q; lia|].
    replace (S (p - 1)) with p by (clear - Epm Epq Hd4 Hdj Hdl Hp6 Hx4 T0 x; lia). replace (S (S (p - 1))) with (S p) by lia.
    change (p4 1) with 4. unfold q. rewrite (pow4_S (S (S p))), (pow4_S (S p)), Epq.
    unfold T1, T0, x. rewrite Epq. revert Hdl Epm Hpm. generalize (p4 p), (p4 (p - 1)). clear. intros Q Q1 Hdl Epm Hpm.
    repeat split; lia. }
  assert (Hk0' : (1 <= k0)%nat) by lia.
  assert (Hwj' : okW (lowW (p4 1 * x) (jw + 1))) by (change (p4 1) with 4; exact Hwj).
  destruct (cl_from p k0 jw 1 x Hk0' Hkj Hp Hsz Hx4 Hdj Hwj' 1 (p - 1) (S q) T1 6 HS ltac:((clear; lia)) ltac:((clear - Epm Epq Hd4 Hdj Hdl Hkj Hp Hp6 Hx4 T0 x; lia)))
    as [HC (u0 & Hu0 & EZ)].
  assert (EA : absF q (Ev w) w (6 * LpN p - 4) (dtsN p) = Some ((u0 ++ repCA (k0 - 1)) ++ [pB; pDp; pB], 2)).
  { replace p with (S (p - 1)) at 2 by (clear - Epm Epq Hd4 Hdj Hdl Hp6 Hx4 T0 x; lia). cbn [dtsN]. rewrite lin3e0_fastphi.LpF_eq. cbn [absF].
    pose proof (LpN_pos (p - 1)) as HL1. pose proof (LpN_S (p - 1)) as HL2. replace (S (p - 1)) with p in HL2 by (clear - Epm Epq Hd4 Hdj Hdl Hp6 Hx4 T0 x; lia).
    assert (B : ((6 <=? 6 * LpN p - 4) && (4 <=? 6 * LpN (p - 1)))%bool = true)
      by (apply andb_true_intro; split; apply N.leb_le; (first [clear - Epm Epq HL1 HL2 HLp Hd4 Hdj Hdl Hp6 Hx4 T0 x; lia | clear - Epm Epq HL1 HL2 Hd4 Hdj Hdl Hp6 Hx4 T0 x; lia | lia])).
    rewrite B. replace (6 * LpN p - 4 - 2) with (6 * LpN p - 6) by (clear; lia). rewrite ET, EL0, <- EZ.
    pose proof (LpN_S (p - 2)) as HL3. replace (S (p - 2)) with (p - 1)%nat in HL3 by (clear - Epm Epq HL1 HL2 Hd4 Hdj Hdl Hp6 Hx4 T0 x; lia). pose proof (LpN_pos (p - 2)) as HL4.
    apply absF_CL; [(clear - Epm Epq Hd4 Hdj Hdl Hp6 Hx4 T0 x; lia) | (clear - Epm Epq HL1 HL2 HL3 HL4 Hd4 Hdj Hdl Hp6 Hx4 T0 x; lia) | | exact HC].
    pose proof (six_LpN (p - 1)) as E6. replace (S (p - 1)) with p in E6 by (clear - Hp6 T0; lia).
    unfold T1. assert (Hge : 2 * p4 p <= 4 * T0) by (unfold T0; rewrite Epq; revert Hdl Hpp; generalize (p4 p); clear; intros; lia).
    revert Hge E6 HL1 HL3 HL4. generalize (p4 p), T0, (LpN (p - 1)), (LpN (p - 2)). clear. intros. lia. }
  assert (Hq2 : (2 <= q)%nat) by (unfold q; lia).
  pose proof (absF_ok (dtsN p) q w (6 * LpN p - 4) _ 2 Hq2 EA) as HA.
  assert (Hi1 : 1 <= idx w) by (rewrite Iw; exact Hr1).
  destruct (abs_run _ _ _ _ _ _ HA hb 0inf (N.to_nat n) 0inf Hw Lw Hq2 Hi1)
    as (KZ & LZ & IZ & EvZ & n1 & Q & _).
  rewrite dtsN_length in LZ. unfold q in LZ.
  assert (Hn1 : 62 <= N.of_nat n1).
  { apply (n1_big p k0 (N.to_nat n) n1 _ _ (6 * LpN p - 4) Hk0 ltac:((clear - Epm Epq Hd4 Hdj Hdl Hkj Hp Hp6 Hx4 T0 x; lia)) Hsz) with (2 := Q).
    pose proof (cellsW_le3 ((u0 ++ repCA (k0 - 1)) ++ [pB; pDp; pB])) as B. rewrite LZ in B.
    assert (N.of_nat (S p + p) = N.of_nat (2 * p + 1)) by lia. lia. }
  destruct (tail_run p k0 hb u0 n1 4100 0inf 0inf Hk0 Hsz Hu0 LZ Hn1 ltac:(lia)) as (Hu & Lu & HE & _).
  destruct (okGS_complete _ HE) as (l & sl & EK).
  unfold mergeB. cbv zeta. rewrite lin3e0_fastphi.LpF_eq, blkFast_eq. fold q hb rho w.
  assert (Eb : ((2 <=? q)%nat && (1 <=? rho) && (rho <? LpN q))%bool = true).
  { apply andb_true_intro; split; [apply andb_true_intro; split|];
      [apply Nat.leb_le; unfold q; lia | apply N.leb_le; exact Hr1 | apply N.ltb_lt; exact Hr2]. }
  rewrite Eb, EA, (splitB_app _ Hu), EK.
  assert (EnA : n + cellsW w + absQ (6 * LpN p - 4) (dtsN p) - cellsW ((u0 ++ repCA (k0 - 1)) ++ [pB; pDp; pB]) = N.of_nat n1)
    by (clear - Q w; lia).
  rewrite EnA.
  assert (Bn : ((2 =? 2) && (62 <=? N.of_nat n1))%bool = true) by (apply andb_true_intro; split; [reflexivity | apply N.leb_le; exact Hn1]).
  rewrite Bn. eexists _, _, _. reflexivity.
Qed.
Lemma T0_facts p dl : dl mod 4 = 0 -> dl <= p4 p ->
  (2 * p4 (S p) - dl) mod 4 = 0 /\ 2 * p4 (S p) - dl + 4 < p4 (S (S p)).
Proof.
  intros Hd4 Hdl. rewrite (pow4_S (S p)), (pow4_S p). pose proof (p4_pos p) as Hp.
  pose proof (N.div_mod dl 4 ltac:(lia)) as D. rewrite Hd4, N.add_0_r in D. split.
  - rewrite D. replace (2 * (4 * p4 p)) with (4 * (2 * p4 p)) by lia. apply sub_mod4. revert Hdl D Hp. generalize (p4 p). clear. intros. lia.
  - revert Hdl Hp. generalize (p4 p). clear. intros. lia.
Qed.
Theorem mergeB_exE p k0 jw s n (dl : N) :
  let q := S p in
  let hb := LpN q <? s in
  let rho := if hb then s - LpN q - 1 else s - 1 in
  let T0 := 2 * p4 (S p) - dl in
  let x := p4 p - dl in
  (2 <= k0)%nat -> (k0 <= jw)%nat -> (2 * k0 + jw <= p)%nat -> 4 * N.of_nat (2 * p + 1) + 7 <= p4 k0 ->
  1 <= rho -> rho < LpN q ->
  (Ev (blkN q rho) - Z.of_N (6 * LpN p - 6) = Z.of_N T0)%Z ->
  dl mod 4 = 0 -> dl <= p4 p ->
  (T0 + 4) mod 64 = 32 -> okW (lowW (T0 + 4) q) ->
  (x / p4 jw) mod 4 <> 3 -> okW (lowW (4 * x) (jw + 1)) ->
  exists PE rhoE nE, mergeB q s n (6 * LpN p - 4) (dtsN p) = Some (PE, rhoE, nE).
Proof.
  intros q hb rho T0 x Hk0 Hkj Hp Hsz Hr1 Hr2 ET Hd4 Hdl H64 HokT Hdj Hwj.
  destruct (T0_facts p dl Hd4 Hdl) as [HT4 HTlt]. fold T0 in HT4, HTlt.
  pose proof (lowW_split (T0 + 4) (q - 2) 2) as SP. replace (q - 2 + 2)%nat with q in SP by (unfold q; (clear - H64 Hdj Hk0 Hkj Hp T0 x; lia)).
  assert (E2 : lowW (T0 + 4) 2 = [pB; pD]).
  { rewrite lin3r20_jumpc.lowW_mod. change (4 ^ N.of_nat 3) with 64. rewrite H64. reflexivity. }
  rewrite E2 in SP. set (u := lowW (4 * ((T0 + 4) / p4 3)) (q - 2)) in *.
  assert (Hu : NF u) by apply NF_lowW.
  rewrite SP in HokT.
  assert (HokE : okG (u ++ [pB; pDp])).
  { apply okW_okG. apply (okW_xfer 1 u Hu [pB; pD] [pB; pDp]); [lia | reflexivity | vm_compute; discriminate | exact HokT |].
    cbn. auto. }
  apply (mergeB_ex p k0 jw s n dl (u ++ [pC; pB; pB]) Hk0 Hkj Hp Hsz Hr1 Hr2 ET Hd4 Hdl); [|exact Hdj|exact Hwj].
  apply landF_ent; [unfold q; (clear - H64 Hdj Hk0 Hkj Hp T0 x; lia) | exact HT4 | exact HTlt | exact SP | exact HokE].
Qed.
Theorem mergeB_exG p k0 jw s n (dl : N) :
  let q := S p in
  let hb := LpN q <? s in
  let rho := if hb then s - LpN q - 1 else s - 1 in
  let T0 := 2 * p4 (S p) - dl in
  let x := p4 p - dl in
  (2 <= k0)%nat -> (k0 <= jw)%nat -> (2 * k0 + jw <= p)%nat -> 4 * N.of_nat (2 * p + 1) + 7 <= p4 k0 ->
  1 <= rho -> rho < LpN q ->
  (Ev (blkN q rho) - Z.of_N (6 * LpN p - 6) = Z.of_N T0)%Z ->
  dl mod 4 = 0 -> dl <= p4 p ->
  okW (lowW T0 q) ->
  (x / p4 jw) mod 4 <> 3 -> okW (lowW (4 * x) (jw + 1)) ->
  exists PE rhoE nE, mergeB q s n (6 * LpN p - 4) (dtsN p) = Some (PE, rhoE, nE).
Proof.
  intros q hb rho T0 x Hk0 Hkj Hp Hsz Hr1 Hr2 ET Hd4 Hdl HokT Hdj Hwj.
  destruct (T0_facts p dl Hd4 Hdl) as [HT4 HTlt]. fold T0 in HT4, HTlt.
  apply (mergeB_ex p k0 jw s n dl (exitW (lowW T0 q)) Hk0 Hkj Hp Hsz Hr1 Hr2 ET Hd4 Hdl); [|exact Hdj|exact Hwj].
  apply landF_gen; [exact HT4 | unfold q; clear - HTlt; lia | exact HokT].
Qed.
Lemma entry_Ev q s (K r : Z) :
  let hb := LpN q <? s in
  let rho := if hb then s - LpN q - 1 else s - 1 in
  1 <= rho -> rho < LpN q -> Z.of_N (bOf q s) = (K - 4 * r)%Z ->
  Ev (blkN q rho) = (K - 4 * r + Cw q hb)%Z.
Proof.
  intros hb rho H2 H3 Hb.
  set (w := blkN q rho).
  assert (Hw : okG w) by (apply blk_okG; exact H3).
  assert (Lw : length w = q) by apply blkN_length.
  assert (Iw : idx w = rho) by (apply idx_blkN; exact H3).
  destruct (stOf_spec q hb rho H3 H2) as (_ & _ & _ & Hsm).
  assert (Est : stOf q hb rho = s).
  { revert H2. unfold stOf, offR, rho, hb. cbn [isOdd levF].
    destruct (N.ltb_spec (LpN q) s); cbn [regN N.eqb Pos.eqb]; intro; lia. }
  rewrite Est in Hsm.
  pose proof (stOf_psi_G q hb w Hw Lw ltac:(lia)) as X. rewrite Iw, Est in X. rewrite psi_t1 in X.
  pose proof (bOf_psi q s Hsm) as EB. rewrite Hb in EB. unfold Cw. lia.
Qed.
Definition mwin (ent : bool) (p k0 jw : nat) (dm : N) : bool :=
  let M := p4 (S (S jw)) in
  let t4 := (M + 4 - dm) mod M in
  let xm := (M - dm) mod M in
  Nat.leb 2 k0 && Nat.leb k0 jw && Nat.leb (2 * k0 + jw + 2) p && (4 * N.of_nat (2 * p + 1) + 7 <=? p4 k0)
  && (dm mod 4 =? 0) && negb (dm =? 0)
  && (if ent then (t4 mod 64 =? 32) && crB4 (S p) (S jw) t4 else crB4 (S p) (S jw) xm)
  && negb ((xm / p4 jw) mod 4 =? 3) && okb (lowW (4 * xm) (jw + 1)).
Lemma mod_shift a b M dm r : M <> 0 -> dm < M -> r <= M -> b * M + dm <= a * M -> 1 <= dm ->
  (a * M - (b * M + dm) + r) mod M = (M + r - dm) mod M.
Proof.
  intros HM Hdm Hr Hle H1.
  assert (Hb : b + 1 <= a) by nia.
  replace (a * M - (b * M + dm) + r) with (M + r - dm + (a - b - 1) * M) by nia.
  apply N.Div0.mod_add.
Qed.
Lemma win_mods M a dl : M <> 0 -> dl <= a * M -> 1 <= dl mod M ->
  (a * M - dl) mod M = (M - dl mod M) mod M /\ (8 * a * M - dl) mod M = (M - dl mod M) mod M /\
  (4 <= M -> (8 * a * M - dl + 4) mod M = (M + 4 - dl mod M) mod M).
Proof.
  intros HM Hdl H1. pose proof (N.div_mod dl M HM) as DM. pose proof (N.mod_lt dl M HM) as Hdm.
  set (dm := dl mod M) in *. set (b := dl / M) in *. clearbody dm b.
  assert (E : dl = b * M + dm) by lia. clear DM. subst dl.
  assert (Hle8 : b * M + dm <= 8 * a * M) by nia.
  split; [|split].
  - replace (a * M - (b * M + dm)) with (a * M - (b * M + dm) + 0) by lia.
    rewrite (mod_shift a b M dm 0 HM Hdm ltac:(lia) Hdl H1). f_equal; lia.
  - replace (8 * a * M - (b * M + dm)) with (8 * a * M - (b * M + dm) + 0) by lia.
    rewrite (mod_shift (8 * a) b M dm 0 HM Hdm ltac:(lia) Hle8 H1). f_equal; lia.
  - intro H4. exact (mod_shift (8 * a) b M dm 4 HM Hdm H4 Hle8 H1).
Qed.
Theorem mergeB_win ent p k0 jw s n (dl : N) :
  let q := S p in
  let hb := LpN q <? s in
  let rho := if hb then s - LpN q - 1 else s - 1 in
  1 <= rho -> rho < LpN q ->
  (Ev (blkN q rho) - Z.of_N (6 * LpN p - 6) = Z.of_N (2 * p4 (S p) - dl))%Z ->
  dl <= p4 p -> mwin ent p k0 jw (dl mod p4 (S (S jw))) = true ->
  exists PE rhoE nE, mergeB q s n (6 * LpN p - 4) (dtsN p) = Some (PE, rhoE, nE).
Proof.
  intros q hb rho Hr1 Hr2 ET Hdl HW. unfold mwin in HW. cbv zeta in HW.
  set (M := p4 (S (S jw))) in *. set (dm := dl mod M) in *.
  apply andb_prop in HW as [HW Hwx]. apply andb_prop in HW as [HW Hdx]. apply andb_prop in HW as [HW Hent].
  apply andb_prop in HW as [HW Hd0]. apply andb_prop in HW as [HW Hd4]. apply andb_prop in HW as [HW Hsz].
  apply andb_prop in HW as [HW Hp]. apply andb_prop in HW as [Hk0 Hkj].
  apply Nat.leb_le in Hk0, Hkj, Hp. apply N.leb_le in Hsz. apply N.eqb_eq in Hd4.
  apply negb_true_iff, N.eqb_neq in Hd0, Hdx.
  assert (HM : M <> 0) by (unfold M; pose proof (p4_pos (S (S jw))); lia).
  assert (Hdm : dm < M) by (apply N.mod_lt; exact HM).
  pose proof (N.div_mod dl M HM) as DM. fold dm in DM.
  destruct (p4_div (S (S jw)) p ltac:(clear - Hp; lia)) as [a Ea]. fold M in Ea.
  assert (Hd4' : dl mod 4 = 0).
  { rewrite <- Hd4. unfold dm, M. symmetry. rewrite (pow4_S (S jw)). apply mod_mod_mul. discriminate. }
  set (T0 := 2 * p4 (S p) - dl). set (x := p4 p - dl).
  assert (H1dm : 1 <= dm) by (revert Hd0; generalize dm; clear; intros; lia).
  assert (Hdl' : dl <= a * M) by (rewrite <- Ea; exact Hdl).
  assert (HM4 : 4 <= M).
  { unfold M. rewrite (pow4_S (S jw)). pose proof (p4_pos (S jw)) as Hq. revert Hq. generalize (p4 (S jw)). clear. intros. lia. }
  destruct (win_mods M a dl HM Hdl' H1dm) as (Ex0 & Et00 & Et4). specialize (Et4 HM4). fold dm in Ex0, Et00, Et4.
  assert (E8 : 2 * p4 (S p) = 8 * a * M).
  { rewrite (pow4_S p), Ea. ring. }
  assert (Ex : x mod M = (M - dm) mod M) by (unfold x; rewrite Ea; exact Ex0).
  assert (Et : ent = true -> (T0 + 4) mod M = (M + 4 - dm) mod M) by (intros _; unfold T0; rewrite E8; exact Et4).
  assert (Et0 : T0 mod M = (M - dm) mod M) by (unfold T0; rewrite E8; exact Et00).
  rewrite <- Ex in Hdx, Hwx. unfold M in Hdx, Hwx.
  rewrite (digit_mod x jw (S (S jw)) ltac:(clear; lia)) in Hdx.
  assert (Hwj : okW (lowW (4 * x) (jw + 1))).
  { apply okb_ok in Hwx. replace (jw + 1)%nat with (S jw) in * by (clear; lia).
    rewrite lin3r20_jumpc.lowW_mod in Hwx |- *. rewrite N.Div0.mul_mod_idemp_r in Hwx. exact Hwx. }
  assert (Hp' : (2 * k0 + jw <= p)%nat) by (clear - Hp; lia).
  assert (Hjq : (S jw <= S p)%nat) by (clear - Hp; lia).
  destruct ent.
  - apply andb_prop in Hent as [H64 Hcr]. apply N.eqb_eq in H64.
    rewrite <- (Et eq_refl) in H64, Hcr.
    destruct (crB4_spec _ _ _ Hcr) as [Hw1 Hc1]. unfold M in Hw1, Hc1. rewrite <- lin3r20_jumpc.lowW_mod in Hw1, Hc1.
    assert (E64 : (T0 + 4) mod 64 = 32).
    { rewrite <- H64. symmetry. unfold M. replace (p4 (S (S jw))) with (64 * p4 (jw - 1)).
      - apply mod_mod_mul. discriminate.
      - change 64 with (p4 3). rewrite <- p4_add. f_equal. f_equal. clear - Hk0 Hkj. lia. }
    exact (mergeB_exE p k0 jw s n dl Hk0 Hkj Hp' Hsz Hr1 Hr2 ET Hd4' Hdl E64 (okW_win (T0 + 4) (S p) (S jw) Hjq Hw1 Hc1) Hdx Hwj).
  - rewrite <- Et0 in Hent.
    destruct (crB4_spec _ _ _ Hent) as [Hw1 Hc1]. unfold M in Hw1, Hc1. rewrite <- lin3r20_jumpc.lowW_mod in Hw1, Hc1.
    exact (mergeB_exG p k0 jw s n dl Hk0 Hkj Hp' Hsz Hr1 Hr2 ET Hd4' Hdl (okW_win T0 (S p) (S jw) Hjq Hw1 Hc1) Hdx Hwj).
Qed.
Theorem mergeB_res ent p k0 jw s n (K r c : Z) :
  let q := S p in
  let hb := LpN q <? s in
  let rho := if hb then s - LpN q - 1 else s - 1 in
  let D0 := (2 * 4 ^ Z.of_nat (S p) - (K + Cw q hb) + Z.of_N (6 * LpN p - 6))%Z in
  1 <= rho -> rho < LpN q -> Z.of_N (bOf q s) = (K - 4 * r)%Z ->
  (0 <= D0 + 4 * r <= 4 ^ Z.of_nat p)%Z -> (r mod 4 ^ Z.of_nat (S jw) = c)%Z ->
  mwin ent p k0 jw (Z.to_N ((D0 + 4 * c) mod 4 ^ Z.of_nat (S (S jw)))) = true ->
  exists PE rhoE nE, mergeB q s n (6 * LpN p - 4) (dtsN p) = Some (PE, rhoE, nE).
Proof.
  intros q hb rho D0 Hr1 Hr2 Hb [Hd1 Hd2] Hres HW.
  pose proof (entry_Ev q s K r Hr1 Hr2 Hb) as EE. fold hb rho in EE.
  assert (EpN : Z.of_N (p4 p) = (4 ^ Z.of_nat p)%Z) by (rewrite N2Z.inj_pow, nat_N_Z; reflexivity).
  assert (EpN1 : Z.of_N (p4 (S p)) = (4 ^ Z.of_nat (S p))%Z) by (rewrite N2Z.inj_pow, nat_N_Z; reflexivity).
  assert (Hpz : (0 < 4 ^ Z.of_nat p)%Z) by (apply Z.pow_pos_nonneg; lia).
  assert (Epz : (4 ^ Z.of_nat (S p) = 4 * 4 ^ Z.of_nat p)%Z) by (rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia; reflexivity).
  apply (mergeB_win ent p k0 jw s n (Z.to_N (D0 + 4 * r)) Hr1 Hr2).
  - assert (G : (Ev (blkN q rho) - Z.of_N (6 * LpN p - 6) = Z.of_N (2 * p4 (S p) - Z.to_N (D0 + 4 * r)))%Z).
    { rewrite EE. revert Hd1 Hd2 Hpz Epz EpN EpN1. unfold D0.
      generalize (Cw q hb), (4 ^ Z.of_nat p)%Z, (4 ^ Z.of_nat (S p))%Z, (p4 p), (p4 (S p)), (6 * LpN p - 6).
      clear. intros. lia. }
    exact G.
  - revert Hd1 Hd2 EpN. generalize (D0 + 4 * r)%Z, (4 ^ Z.of_nat p)%Z, (p4 p). clear. intros. lia.
  - assert (Hm : (0 < 4 ^ Z.of_nat (S jw))%Z) by (apply Z.pow_pos_nonneg; lia).
    assert (EM : (4 ^ Z.of_nat (S (S jw)) = 4 * 4 ^ Z.of_nat (S jw))%Z) by (rewrite (Nat2Z.inj_succ (S jw)), Z.pow_succ_r by lia; reflexivity).
    assert (EW : Z.to_N (D0 + 4 * r) mod p4 (S (S jw)) = Z.to_N ((D0 + 4 * c) mod 4 ^ Z.of_nat (S (S jw)))).
    { assert (E1 : ((D0 + 4 * r) mod 4 ^ Z.of_nat (S (S jw)) = (D0 + 4 * c) mod 4 ^ Z.of_nat (S (S jw)))%Z).
      { pose proof (Z.div_mod r (4 ^ Z.of_nat (S jw)) ltac:(lia)) as D. rewrite Hres in D.
        rewrite EM. set (m := (4 ^ Z.of_nat (S jw))%Z) in *. set (t := (r / m)%Z) in *.
        replace (D0 + 4 * r)%Z with (D0 + 4 * c + t * (4 * m))%Z by (rewrite D; ring).
        apply Z.mod_add. clear - Hm. lia. }
      rewrite <- E1. rewrite Z2N.inj_mod by (first [exact Hd1 | rewrite EM; clear - Hm; lia]).
      f_equal. rewrite Z2N.inj_pow by (clear; lia). f_equal; clear; lia. }
    rewrite EW. exact HW.
Qed.
