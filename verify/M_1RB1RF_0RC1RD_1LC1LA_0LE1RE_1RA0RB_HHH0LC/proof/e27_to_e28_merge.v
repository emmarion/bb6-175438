(* 4 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require Import b2_to_r6_sym c0_to_c0_closure c2_to_c9_glue c6_to_m1_ucert d0_to_e12_ret d31_to_e16_pi d40_to_r20_jumpc e12_to_e17_bval
 e17_to_e19_step e17_to_f74_low e19_chain_to_chain e22_aend_to_aend e28_to_e272_landing.
From L3 Require lin3e19_cert.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e27_merge.
Import lin3t_round lin3b1_jump lin3r13_psi lin3r20_round lin3r20_jumpc lin3s7_blk lin3e9_unit lin3e15_psi lin3e15_cross lin3e16_turn lin3e17_abs
 lin3e17_val lin3e17_ddj lin3e17_law lin3e17_bval lin3e17_valb.
Lemma psiE_Ev PE w : okG w -> length w = PE ->
  psi (FE PE tE) (idx w) = (Ev w - 4 * Z.of_nat PE - 8)%Z.
Proof.
  intros Hok Hl. destruct (okG_blk w Hok) as (_ & Hlt & Hb). rewrite Hl in Hlt, Hb.
  pose proof (psi_fam_G (FE PE tE) (idx w) (or_introl eq_refl)) as E. cbn [maxSN levF] in E.
  unfold rrF in E. cbn [isOdd levF] in E. rewrite Hb in E. specialize (E ltac:(clear - Hlt;lia) Hlt).
  rewrite E. unfold offF, rrF, hdF, baseF. cbn [isOdd tlen tc length]. lia.
Qed.
Definition Cw (q : nat) (hb : bool) : Z :=
  (psi (FO q tE) 0 - Z.of_nat (lin3s3_fdesc.usedEndF q t1) - Z.of_nat (cQ q) - 1 - Kc (FO q t1) (regN hb))%Z.
Definition OGc (q : nat) (K : Z) (hb : bool) : Z :=
  (- (32 * 4 ^ Z.of_nat (q - 1) + 1) * (K + Cw q hb) + K - 3 * Z.of_N (offR (FO q t1) (regN hb)) + CB q (hdd hb))%Z.
Definition PEc (q : nat) (K : Z) (hb : bool) : Z :=
  (- 32 * (4 ^ Z.of_nat (q - 1) * (K + Cw q hb) - cK (q - 1)) + 2048 * 4 ^ Z.of_nat (2 * q - 3) * (Z.of_nat (hdd hb) + 1)
   + 12 - 4 * Z.of_nat (2 * q + 2) - 8)%Z.
End lin3e27_merge.

Module lin3r4_law.
Import lin3b1_jump lin3s7_blk.
Local Open Scope N_scope.
Lemma offp_ge1 x l : nfz x = true -> 1 <= offp x l.
Proof. destruct x; cbn; intro H; try discriminate; lia. Qed.
Lemma valW_app_ge u v : NF u -> N.of_nat (length u) + valW v <= valW (u ++ v).
Proof.
  induction u as [|x u IH]; intro HN; [cbn; lia|]. inversion HN as [|? ? Hx HN']; subst.
  cbn [app valW length]. pose proof (offp_ge1 x (LpN (length (u ++ v))) Hx). specialize (IH HN'). lia.
Qed.
Local Open Scope nat_scope.
End lin3r4_law.

Module lin3e28_cert.
Import lin3t_round lin3k_phi lin3b1_jump lin3c2_coll lin3d31_child lin3m3_child lin3r13_psi lin3r14_win lin3s7_blk lin3s7_cells lin3r20_jumpc
 lin3e0_fastphi lin3e19_land lin3e19_head lin3e19_step lin3e19_can lin3e19_cert lin3e28_head lin3e28_step lin3e28_crit lin3xs8_can.
Local Open Scope N_scope.
Ltac gen4 := repeat match goal with
  | |- context [4 ^ ?k] => let X := fresh "X" in set (X := 4 ^ k) in *; clearbody X
  | H : context [4 ^ ?k] |- _ => let X := fresh "X" in set (X := 4 ^ k) in *; clearbody X
  end.
Lemma p4_le_Lp P : p4 P <= LpN P.
Proof. pose proof (LpN_q P) as H. rewrite (pow4_S P) in H. pose proof (p4_pos P). lia. Qed.
Theorem tail_sharp P k0 j Y : let n := S P in let M := p4 (S j) in let y := Y mod M in
  let ea' := (M - (2 * y + 2) mod M) mod M in let eb' := (4 * ea' + 8) mod M in
  (1 <= k0)%nat -> (k0 <= j)%nat -> (2 * k0 + j + 2 <= n)%nat -> 8 * N.of_nat n + 7 <= p4 k0 ->
  Y mod 2 = 1 -> 15 * Y < 44 * p4 n ->
  crB4 n j ea' = true -> crB n j eb' = true ->
  forall s0 h0 W0 G, OSt n h0 W0 s0 -> 1 <= G -> 6 * p4 n + G + 4 * nfrz W0 = Tv W0 + hvO n h0 + 2 * Y + 2 ->
  exists cs fin sf, chainb n s0 G (gapsN (P - 1) ++ [6]) cs fin = Some ((2 * P + 3)%nat, sf, 4%nat) /\
                    sf <= 2 * LpN (2 * P + 3).
Proof.
  intros n M y ea' eb' Hk0 Hkj Hn Hsz Hodd Hsize Ha Hb s0 h0 W0 G HS HG EV.
  destruct (crB4_spec _ _ _ Ha) as [Hwa Hca]. destruct (crB_spec _ _ _ Hb) as [Hwb Hcb].
  assert (HM : M <> 0) by (unfold M; pose proof (p4_pos (S j)); (clear - H; lia)).
  assert (Hn3 : (j + 4 <= n)%nat) by (clear - Hn Hk0 Hkj; lia).
  assert (Epn : p4 n = 4 * p4 (n - 1)).
  { replace n with (S (n - 1)) at 1 by (clear - Hn3; lia). apply pow4_S. }
  assert (Hq1 : 4 <= p4 (n - 1)).
  { replace (n - 1)%nat with (S (n - 2)) by (clear - Hn3; lia). rewrite pow4_S. pose proof (p4_pos (n - 2)) as Hp. revert Hp. generalize (p4 (n - 2)). clear. intros. lia. }
  set (ea := 6 * p4 n - 2 * Y - 2).
  assert (Eea : ea + 2 * Y + 2 = 6 * p4 n) by (unfold ea; clear - Hsize Epn Hq1; gen4; lia).
  assert (Hlo : 8 * p4 (n - 1) < 15 * (ea + 2)) by (clear - Eea Hsize Epn Hq1; gen4; lia).
  assert (Hhi : ea < 2 * p4 (S n)) by (rewrite (pow4_S n); clear - Eea Epn Hq1; gen4; (clear - Eea Epn Hq1 ea; lia)).
  assert (He4 : ea mod 4 = 0).
  { pose proof (N.div_mod Y 2 ltac:((clear; lia))) as DY. rewrite Hodd in DY.
    assert (E : ea = 4 * (6 * p4 (n - 1)) - 4 * (Y / 2 + 1)) by (clear - Eea Epn DY; gen4; lia).
    rewrite E. apply sub_mod4. clear - Eea Epn DY. gen4. lia. }
  destruct (p4_div (S j) n ltac:(clear - Hn3; lia)) as [cn Ecn].
  destruct (p4_div (S j) (n - 1) ltac:(clear - Hn3; lia)) as [cm Ecm]. fold M in Ecn, Ecm.
  assert (Em : ea mod M = ea').
  { unfold ea', y. rewrite <- (N.Div0.add_mod_idemp_l (2 * (Y mod M))), N.Div0.mul_mod_idemp_r, N.Div0.add_mod_idemp_l.
    apply mod_neg; [exact HM|].
    replace (ea + (2 * Y + 2)) with (6 * p4 n) by (clear - Eea; gen4; lia). rewrite Ecn, N.mul_assoc. apply N.Div0.mod_mul. }
  set (eb := 4 * ea + 8 - 2 * p4 (n - 1)).
  assert (Emb : eb mod M = eb').
  { unfold eb', eb. rewrite <- Em.
    rewrite <- (N.Div0.add_mod_idemp_l (4 * (ea mod M))), N.Div0.mul_mod_idemp_r, N.Div0.add_mod_idemp_l.
    rewrite Ecm. rewrite Ecm in Hlo.
    rewrite <- (N.Div0.mod_add (4 * ea + 8 - 2 * (cm * M)) (2 * cm) M).
    f_equal. clear - Hlo. gen4. lia. }
  rewrite <- Em in Hwa, Hca. rewrite <- Emb in Hwb, Hcb.
  unfold M in Hwa, Hwb, Hca, Hcb. rewrite <- lin3r20_jumpc.lowW_mod in Hwa, Hwb, Hca, Hcb.
  apply (tail_ex_sharp P k0 j ea Hk0 Hkj Hn Hsz He4 Hlo Hhi Hwa Hca Hwb Hcb s0 h0 W0 G HS HG).
  clearbody ea. change (hvO (S P) h0) with (hvO n h0). clear - EV Eea. gen4. lia.
Qed.
Definition head1B (k : nat) (w : list ps) (cmax : N) : bool :=
  match w with
  | y :: v2 =>
    match rndK k (rpf f0 (plo y) v2) with
    | Some (z :: r, c) => (Tv (z :: r) + cmax + 7 <=? 4 ^ N.of_nat (S (S (length r)))) && okb (z :: r) && forallb nfz (z :: r)
                          && Nat.eqb (length r) (length v2)
                          && (Tv (z :: r) + N.of_nat c =? Tv (rpf f0 (plo y) v2)) && (N.of_nat c <=? cmax)
    | _ => false
    end
  | [] => false
  end.
Lemma odd_of_mod4 Y r : Y mod 4 = r -> r mod 2 = 1 -> Y mod 2 = 1.
Proof.
  intros H Hr. pose proof (N.div_mod Y 4 ltac:(lia)) as D. rewrite H in D.
  rewrite D. replace (4 * (Y / 4) + r) with (r + (2 * (Y / 4)) * 2) by lia. rewrite N.Div0.mod_add. exact Hr.
Qed.
(* One child certificate for every kind of word: Ok says what the last digits must allow, Bt tests it on the lowest j digits, cert1 is the certificate for one such word.
   cert_num1_sharp here (legal words) and the three tails of lin3zg_tail are its instances; 15Y < 44*4^n is the sharp size bound. *)
Section Word.
Variables (Ok : list ps -> Prop) (Bt : nat -> nat -> N -> bool).
Hypothesis Bmod : forall n j e, Bt n j (e mod p4 (S j)) = Bt n j e.
Hypothesis Blow : forall n j e, (j<=n)%nat -> Bt n j e=true -> Ok (lowW e n).
Hypothesis cert1 : forall P rho gbc c Yd (kr ur : nat) w h0 W0,
  (2 <= P)%nat -> rho <= LpN (S P) - 1 -> 2 <= gbc ->
  dsweep (VplN (S P)) tE = Some (Yd, tE, c) ->
  rts_eqb Yd (enc (lin3e1b_fastphi2.phiONW2 P (2 * lin3e0_fastphi.LpF P - 2))) = true ->
  NF w -> Ok w -> length w=S P ->
  (Z.of_N (Tv w)-(4*Z.of_nat (S P)+8) = psi (FE (S P) tE) rho - Z.of_N (gbc-1))%Z ->
  (iterC kr (enc (2::dg w++[0;1])%nat) tE =
     Some (enc ((2 :: [N.to_nat h0]) ++ dg W0 ++ [0])%nat, tE, ur)) ->
  (h0 = 0 \/ h0 = 1) -> okW W0 -> fzl W0 = true -> length W0 = S P -> 1 <= valW W0 ->
  N.of_nat ur <= 6 * LpN P ->
  (exists cs fin sf, chainb (S P) (valW W0 + offO (S P) h0) (6 * LpN P - N.of_nat ur) (gapsN (P - 1) ++ [6]) cs fin =
                       Some ((2 * P + 3)%nat, sf, 4%nat) /\ sf <= 2 * LpN (2 * P + 3)) ->
  exists ct sf inc, childChk P rho gbc ct = Some ((2 * P + 3)%nat, sf, 4%nat, inc, c) /\ sf <= 2 * LpN (2 * P + 3).
Theorem cert_word P rho gbc c Yd Y k0 j k :
  (2 <= P)%nat -> rho <= LpN (S P) - 1 -> 4 <= gbc ->
  dsweep (VplN (S P)) tE = Some (Yd, tE, c) ->
  rts_eqb Yd (enc (lin3e1b_fastphi2.phiONW2 P (2 * lin3e0_fastphi.LpF P - 2))) = true ->
  (Z.of_N Y = psi (FE (S P) tE) rho - Z.of_N gbc + (4 * Z.of_nat (S P) + 8))%Z ->
  15 * Y < 44 * p4 (S P) -> Y mod 4 = 3 ->
  let M := p4 (S j) in let y := Y mod M in let yl := (y + 1) mod M in
  let ea' := (M - (2 * y + 2) mod M) mod M in let eb' := (4 * ea' + 8) mod M in
  (1 <= k0)%nat -> (k0 <= j)%nat -> (2 * k0 + j + 2 <= S P)%nat -> 8 * N.of_nat (S P) + 7 <= p4 k0 ->
  crB4 (S P) j ea' = true -> crB (S P) j eb' = true -> Bt (S P) j yl = true ->
  head1B k (lowW yl j) (8 * N.of_nat (S P)) = true ->
  exists ct sf inc, childChk P rho gbc ct = Some ((2 * P + 3)%nat, sf, 4%nat, inc, c) /\ sf <= 2 * LpN (2 * P + 3).
Proof.
  intros HP Hr Hg Ed EY EYv Hsz Hmod M y yl ea' eb' Hk0 Hkj Hn Hs0 Ha Hb Hy HB.
  set (n := S P) in *.
  assert (Hodd : Y mod 2 = 1) by (apply (odd_of_mod4 Y 3 Hmod); reflexivity).
  assert (Hpj : p4 k0 <= p4 j) by (apply N.pow_le_mono_r; [(clear; lia) | clear - Hkj; lia]).
  assert (Hs4 : 4 * N.of_nat n + 7 <= p4 j) by (clear - Hs0 Hpj; gen4; lia).
  assert (Hj1 : (1 <= j)%nat) by (clear - Hk0 Hkj; lia). assert (Hjn : (S j <= n)%nat) by (clear - Hn Hk0; lia).
  set (Yl := Y + 1).
  assert (Eyl : Yl mod M = yl) by (unfold yl, y, Yl; rewrite N.Div0.add_mod_idemp_l; reflexivity).
  unfold M in Eyl. rewrite <- Eyl in Hy, HB. rewrite Bmod in Hy.
  rewrite <- lin3r20_jumpc.lowW_mod in HB.
  assert (Yl4 : Yl mod 4 = 0).
  { unfold Yl. pose proof (N.div_mod Y 4 ltac:((clear; lia))) as D. rewrite Hmod in D. rewrite D.
    replace (4 * (Y / 4) + 3 + 1) with ((Y / 4 + 1) * 4) by (clear; lia). apply N.Div0.mod_mul. }
  assert (HYlt : Yl < p4 (S n)).
  { unfold Yl. rewrite (pow4_S n). pose proof (p4_pos n) as Hp. clear - Hsz Hp. gen4. lia. }
  assert (ETv : Tv (lowW Yl n) = Yl).
  { pose proof (Tv_lowW Yl n) as E. rewrite Yl4, N.add_0_r, (N.mod_small _ _ HYlt) in E. exact E. }
  assert (Hjn' : (j <= n)%nat) by (clear - Hjn; lia).
  pose proof (Blow n j Yl Hjn' Hy) as HokJ.
  pose proof (NF_lowW Yl n) as HnJ. pose proof (lowW_length Yl n) as HlJ.
  destruct (lowW_hi (n - j) j Yl) as [u Eu]. replace (n - j + j)%nat with n in Eu by (clear - Hjn; lia).
  assert (Lu : length u = (n - j)%nat).
  { pose proof (f_equal (@length ps) Eu) as L. rewrite length_app, !lowW_length in L. clear - L Hjn. lia. }
  destruct u as [|x u]; [cbn [length] in Lu; clear - Lu Hjn; lia|].
  destruct j as [|m]; [clear - Hj1; lia|]. rewrite lowW_S in Eu, HB.
  set (y0 := pairOf ((Yl / p4 (S m)) mod 4)) in *. set (v2 := lowW Yl m) in *.
  cbn [head1B] in HB.
  destruct (rndK k (rpf f0 (plo y0) v2)) as [[[|z r] c0]|] eqn:EK; try discriminate.
  apply andb_prop in HB as [HB Hc]. apply andb_prop in HB as [HB HTv]. apply andb_prop in HB as [HB Hlen].
  apply andb_prop in HB as [HB Hnfz]. apply andb_prop in HB as [Hz Hokb].
  apply N.leb_le in Hc, Hz. apply N.eqb_eq in HTv. apply Nat.eqb_eq in Hlen.
  rewrite Eu in ETv, HokJ, HnJ, HlJ. cbn [app] in ETv, HokJ, HnJ, HlJ.
  set (v := u ++ y0 :: v2) in *.
  pose proof (Forall_inv HnJ) as Hx. pose proof (Forall_inv_tail HnJ) as Hv. cbv beta in Hx.
  assert (Esp : rpf f0 (plo x) v = rpu (plo x) (u ++ [y0]) ++ rpf f0 (plo y0) v2).
  { unfold v. replace (u ++ y0 :: v2) with ((u ++ [y0]) ++ v2) by (rewrite <- app_assoc; reflexivity).
    rewrite rpf_app, lastb_snoc. reflexivity. }
  set (W0 := rpu (plo x) (u ++ [y0]) ++ z :: r).
  assert (HK : rndK k (rpf f0 (plo x) v) = Some (W0, c0)).
  { rewrite Esp. apply rndK_app; [apply NF_rpu | exact EK]. }
  assert (Hzr : NF (z :: r)).
  { unfold NF. apply Forall_forall. rewrite forallb_forall in Hnfz. exact Hnfz. }
  assert (HnW : NF W0) by (apply NF_app; split; [apply NF_rpu | exact Hzr]).
  assert (Lv2 : length v2 = m) by apply lowW_length.
  assert (LW : length W0 = n).
  { unfold W0. rewrite length_app, rpu_length, length_app. cbn [length] in Lu |- *. clear - Lu Hlen Lv2 Hjn. lia. }
  assert (HokW : okW W0).
  { apply okW_crit2; [apply NF_rpu | exact (okb_ok _ Hokb) |].
    pose proof (sD_NF_bnd _ HnW) as B. fold W0. rewrite LW in B. cbn [length]. fold n in Hz. clear - B Hz. gen4. lia. }
  set (h0 := N.of_nat (phi_ x)).
  assert (Hh0 : h0 = 0 \/ h0 = 1) by (unfold h0; destruct x; cbn; auto).
  assert (Hc8 : N.of_nat (2 + c0) + 5 <= LpN P).
  { pose proof (p4_le_Lp P) as HL. assert (Hkp : p4 k0 <= p4 P) by (apply N.pow_le_mono_r; [(clear; lia) | clear - Hn Hk0; lia]).
    clear - HL Hkp Hs0 Hc. gen4. lia. }
  apply (cert1 P rho gbc c Yd (S k) (2 + c0) (x :: v) h0 W0 HP Hr); try assumption.
  - clear - Hg. lia.
  - rewrite ETv. unfold Yl. fold n. clear - EYv Hg. lia.
  - unfold h0. rewrite Nat2N.id. exact (head1 x v k W0 c0 HnJ HK).
  - apply fzl_NF. exact HnW.
  - apply valW_NF_pos; [exact HnW|]. intro E. rewrite E in LW. cbn in LW. unfold n in LW. discriminate.
  - clear - Hc8. lia.
  - assert (HS0 : OSt n h0 W0 (valW W0 + offO n h0)) by (apply OSt_NF; try assumption; unfold n; clear; lia).
    apply (tail_sharp P k0 (S m) Y Hk0 Hkj Hn Hs0 Hodd Hsz Ha Hb _ h0 W0 _ HS0); [clear - Hc8; lia|].
    fold n. rewrite (nfrz_NF _ HnW).
    assert (ET0 : Tv W0 + N.of_nat c0 = Tv (rpf f0 (plo x) v)).
    { rewrite Esp. unfold W0. rewrite !Tv_app, rpf_length. cbn [length]. rewrite Hlen. clear - HTv. lia. }
    pose proof (Tv_rp v (plo x) Hv (plo_le1 x Hx)) as T2. pose proof (tdg_pl x Hx) as T3.
    cbn [Tv] in ETv. cbn [length] in HlJ.
    assert (Lv : length v = P) by (unfold n in HlJ; clear - HlJ; lia). rewrite Lv in T2, ETv. fold n in T2, ETv.
    pose proof (LpN_q P) as HLq. fold n in HLq.
    unfold hvO. rewrite (pow4_S n).
    assert (EYl : Yl = Y + 1) by reflexivity.
    set (Q := p4 n) in *. clearbody Q Yl.
    clear - ET0 T2 T3 ETv HLq EYl Hx Hh0 Hc8 Hsz. unfold h0 in *.
    destruct x; cbn in Hx; try discriminate; cbn [phi_ plo tdg N.of_nat Pos.of_succ_nat] in *; lia.
Qed.
Definition gateT (n k0 j k:nat) y :=
 let M:=p4 (S j) in let yl:=(y+1) mod M in
 let ea:=(M-(2*y+2) mod M) mod M in let eb:=(4*ea+8) mod M in
 Nat.leb 1 k0 && Nat.leb k0 j && (2*N.of_nat k0+N.of_nat j+2<=?N.of_nat n) &&
 (8*N.of_nat n+7<=?p4 k0) && crB4 n j ea && crB n j eb &&
 (y mod 4=?3) && Bt n j yl && head1B k (lowW yl j) (8*N.of_nat n).
Theorem word_child P rho gbc c Yd Y k0 j k :
  (2 <= P)%nat -> rho <= LpN (S P) - 1 -> 4 <= gbc ->
  dsweep (VplN (S P)) tE = Some (Yd, tE, c) ->
  rts_eqb Yd (enc (lin3e1b_fastphi2.phiONW2 P (2 * lin3e0_fastphi.LpF P - 2))) = true ->
  (Z.of_N Y = psi (FE (S P) tE) rho - Z.of_N gbc + (4 * Z.of_nat (S P) + 8))%Z ->
  15 * Y < 44 * p4 (S P) -> gateT (S P) k0 j k (Y mod p4 (S j)) = true ->
  exists ct sf inc, childChk P rho gbc ct = Some ((2 * P + 3)%nat, sf, 4%nat, inc, c) /\ sf <= 2 * LpN (2 * P + 3).
Proof.
 intros P0 R G S0 E V U H. unfold gateT in H. cbv zeta in H.
 apply andb_prop in H as [H B]. apply andb_prop in H as [H W].
 apply andb_prop in H as [H A]. apply andb_prop in H as [H D].
 apply andb_prop in H as [H C]. apply andb_prop in H as [H T].
 apply andb_prop in H as [H L]. apply andb_prop in H as [K J].
 apply N.eqb_eq in A. rewrite mod4_low in A.
 apply N.leb_le in T,L. apply Nat.leb_le in K,J.
 exact (cert_word P rho gbc c Yd Y k0 j k P0 R G S0 E V U A K J
   ltac:(clear - L;lia) T C D W B).
Qed.
End Word.
Theorem cert_num1_sharp P rho gbc c Yd Y k0 j k :
  (2 <= P)%nat -> rho <= LpN (S P) - 1 -> 4 <= gbc ->
  dsweep (VplN (S P)) tE = Some (Yd, tE, c) ->
  rts_eqb Yd (enc (lin3e1b_fastphi2.phiONW2 P (2 * lin3e0_fastphi.LpF P - 2))) = true ->
  (Z.of_N Y = psi (FE (S P) tE) rho - Z.of_N gbc + (4 * Z.of_nat (S P) + 8))%Z ->
  15 * Y < 44 * p4 (S P) -> Y mod 4 = 3 ->
  let M := p4 (S j) in let y := Y mod M in let yl := (y + 1) mod M in
  let ea' := (M - (2 * y + 2) mod M) mod M in let eb' := (4 * ea' + 8) mod M in
  (1 <= k0)%nat -> (k0 <= j)%nat -> (2 * k0 + j + 2 <= S P)%nat -> 8 * N.of_nat (S P) + 7 <= p4 k0 ->
  crB4 (S P) j ea' = true -> crB (S P) j eb' = true -> crB4 (S P) j yl = true ->
  head1B k (lowW yl j) (8 * N.of_nat (S P)) = true ->
  exists ct sf inc, childChk P rho gbc ct = Some ((2 * P + 3)%nat, sf, 4%nat, inc, c) /\ sf <= 2 * LpN (2 * P + 3).
Proof.
  apply (cert_word okW crB4).
  - intros n i e. unfold crB4. rewrite <- lin3r20_jumpc.lowW_mod. reflexivity.
  - intros n i e L H. destruct (crB4_spec _ _ _ H) as [A B]. exact (okW_win e n i L A B).
  - clear. intros P rho gbc c Yd kr ur w h0 W0 HP Hr Hg Ed EY Hn Hok Hl Epsi HI Hh0 Hok0 Hf0 Hl0 Hv0 Hur HC.
    apply (cert_exG P rho gbc c Yd 1 kr ur w h0 W0); try assumption; [lia| |].
    + assert (HE : ESt (S P) w (valW w)) by (unfold ESt; repeat split; [exact Hok|apply fzl_NF; exact Hn|exact Hl|lia]).
      destruct (ESt_facts _ _ _ HE) as (_ & _ & Hpsi). rewrite (nfrz_NF _ Hn) in Hpsi. change (N.of_nat 1) with 1. clear - Hpsi Epsi. lia.
    + intros s K Hps. rewrite (resume1 _ s K Hn Hps). exact HI.
Qed.
Lemma lowW_split e a k : lowW e (a + k) = lowW (4 * (e / p4 (S k))) a ++ lowW e k.
Proof.
  induction a as [|a IH]; [reflexivity|]. cbn [Nat.add]. rewrite !lowW_S, IH. cbn [app]. f_equal. f_equal. f_equal.
  rewrite (pow4_S a), N.Div0.div_mul_cancel_l by lia.
  rewrite N.Div0.div_div. f_equal. rewrite <- p4_add. f_equal. lia.
Qed.
Lemma mod_pred Y M : M <> 0 -> 1 <= Y mod M -> (Y - 1) mod M = Y mod M - 1.
Proof.
  intros HM H1. pose proof (N.div_mod Y M HM) as DM. pose proof (N.mod_lt Y M HM) as LM.
  replace (Y - 1) with (Y mod M - 1 + (Y / M) * M) by lia. rewrite N.Div0.mod_add. apply N.mod_small. lia.
Qed.
Lemma m189 Y : Y mod 256 = 189 ->
  Y mod 4 = 1 /\ (Y + 3) mod 4 = 0 /\ (Y - 1) mod 4 = 0 /\ (Y + 3) / 256 = (Y - 1) / 256 /\
  (Y + 3) mod 256 = 192 /\ (Y - 1) mod 256 = 188 /\ Y - 1 + 1 = Y.
Proof.
  intro H. pose proof (N.div_mod Y 256 ltac:(lia)) as D. rewrite H in D. set (t := Y / 256) in *. clearbody t. subst Y.
  replace (256 * t + 189) with (1 + (64 * t + 47) * 4) at 1 by lia.
  replace (256 * t + 189 + 3) with ((64 * t + 48) * 4) at 1 by lia.
  replace (256 * t + 189 - 1) with ((64 * t + 47) * 4) at 1 by lia.
  replace (256 * t + 189 + 3) with (192 + t * 256) by lia.
  replace (256 * t + 189 - 1) with (188 + t * 256) by lia.
  rewrite !N.Div0.mod_add, !N.Div0.mod_mul, !N.div_add by lia. repeat split. lia.
Qed.
Definition w3B (cmax : N) (w : list ps) : bool :=
  match w with
  | y0 :: v2 => let R := rpu (plo y0) v2 ++ [pDp] in okb R && (Tv R + cmax + 7 <=? 4 ^ N.of_nat (S (length R)))
  | [] => false
  end.
Lemma rpu_app v1 : forall b v2, rpu b (v1 ++ v2) = rpu b v1 ++ rpu (lastb b v1) v2.
Proof. induction v1 as [|y v1 IH]; intros b v2; [reflexivity|]. cbn [app rpu lastb]. rewrite IH. reflexivity. Qed.
Theorem cert_num3_sharp P rho gbc c Yd Y k0 j :
  (2 <= P)%nat -> rho <= LpN (S P) - 1 -> 4 <= gbc ->
  dsweep (VplN (S P)) tE = Some (Yd, tE, c) ->
  rts_eqb Yd (enc (lin3e1b_fastphi2.phiONW2 P (2 * lin3e0_fastphi.LpF P - 2))) = true ->
  (Z.of_N Y = psi (FE (S P) tE) rho - Z.of_N gbc + (4 * Z.of_nat (S P) + 8))%Z ->
  15 * Y < 44 * p4 (S P) -> Y mod 256 = 189 -> (3 <= j)%nat ->
  let M := p4 (S j) in let y := Y mod M in let yl := (y + 3) mod M in
  let ea' := (M - (2 * y + 2) mod M) mod M in let eb' := (4 * ea' + 8) mod M in
  (1 <= k0)%nat -> (k0 <= j)%nat -> (2 * k0 + j + 2 <= S P)%nat -> 8 * N.of_nat (S P) + 7 <= p4 k0 ->
  crB4 (S P) j ea' = true -> crB (S P) j eb' = true -> crB4 (S P) j yl = true ->
  w3B (4 * N.of_nat (S P)) (lowW (y - 1) j) = true ->
  exists ct sf inc, childChk P rho gbc ct = Some ((2 * P + 3)%nat, sf, 4%nat, inc, c) /\ sf <= 2 * LpN (2 * P + 3).
Proof.
  intros HP Hr Hg Ed EY EYv Hsz Hmod Hj3 M y yl ea' eb' Hk0 Hkj Hn Hs0 Ha Hb Hy HB.
  destruct (crB4_spec _ _ _ Hy) as [WY CY].
  set (n := S P) in *.
  destruct (m189 Y Hmod) as (Hmod4 & Yl4 & Ys4 & Edq & El3n & Es3n & EYs).
  assert (Hodd : Y mod 2 = 1) by (apply (odd_of_mod4 Y 1 Hmod4); reflexivity).
  assert (Hj1 : (1 <= j)%nat) by (clear - Hk0 Hkj; lia). assert (Hjn : (S j <= n)%nat) by (clear - Hn Hk0; lia).
  assert (HM : M <> 0) by (unfold M; pose proof (p4_pos (S j)); (clear - H; lia)).
  set (Yl := Y + 3). set (Ys := Y - 1).
  assert (Eyl : Yl mod M = yl) by (unfold yl, y, Yl; rewrite N.Div0.add_mod_idemp_l; reflexivity).
  assert (Eys : Ys mod M = y - 1).
  { unfold Ys, y. apply mod_pred; [exact HM|].
    pose proof (mod4_low Y j) as E4. fold M in E4. rewrite Hmod4 in E4.
    destruct (N.eq_dec (Y mod M) 0) as [E0|E0]; [rewrite E0 in E4; change (0 mod 4) with 0 in E4; discriminate|].
    revert E0. generalize (Y mod M). clear. intros. lia. }
  rewrite <- Eyl in CY, WY. rewrite <- Eys in HB. unfold M in CY, WY, HB. rewrite <- lin3r20_jumpc.lowW_mod in WY, CY, HB.
  assert (HYlt : Yl < p4 (S n)).
  { unfold Yl. rewrite (pow4_S n). pose proof (p4_pos n) as Hp.
    assert (H16 : 16 <= p4 n).
    { replace n with (S (S (n - 2))) by (unfold n; clear - HP; lia). rewrite !pow4_S. pose proof (p4_pos (n - 2)) as Hq.
      revert Hq. generalize (p4 (n - 2)). clear. intros. lia. }
    clear - Hsz H16. gen4. lia. }
  assert (HYslt : Ys < p4 (S n)) by (unfold Ys, Yl in *; clear - HYlt; gen4; lia).
  fold Yl in Yl4. fold Ys in Ys4.
  assert (ETv : Tv (lowW Yl n) = Yl).
  { pose proof (Tv_lowW Yl n) as E. rewrite Yl4, N.add_0_r, (N.mod_small _ _ HYlt) in E. exact E. }
  assert (ETs : Tv (lowW Ys n) = Ys).
  { pose proof (Tv_lowW Ys n) as E. rewrite Ys4, N.add_0_r, (N.mod_small _ _ HYslt) in E. exact E. }
  assert (Hjn' : (j <= n)%nat) by (clear - Hjn; lia).
  pose proof (okW_win Yl n j Hjn' WY CY) as HokJ.
  change 256 with (p4 4) in Edq. fold Yl Ys in Edq.
  assert (El3 : lowW Yl 3 = [pA; pD; pD]).
  { rewrite lin3r20_jumpc.lowW_mod. change (4 ^ N.of_nat 4) with 256. unfold Yl. rewrite El3n. reflexivity. }
  assert (Es3 : lowW Ys 3 = [pB; pA; pA]).
  { rewrite lin3r20_jumpc.lowW_mod. change (4 ^ N.of_nat 4) with 256. unfold Ys. rewrite Es3n. reflexivity. }
  pose proof (lowW_split Yl (n - 3) 3) as SL. pose proof (lowW_split Ys (n - 3) 3) as SS.
  replace (n - 3 + 3)%nat with n in SL, SS by (clear - Hjn Hj3; lia).
  rewrite Edq, El3 in SL. rewrite Es3 in SS.
  set (uu := lowW (4 * (Ys / p4 4)) (n - 3)) in *.
  assert (Luu : length uu = (n - 3)%nat) by apply lowW_length.
  pose proof (NF_lowW (4 * (Ys / p4 4)) (n - 3)) as Huu. fold uu in Huu.
  destruct uu as [|x vu]; [cbn [length] in Luu; clear - Luu Hjn Hj3; lia|].
  pose proof (Forall_inv Huu) as Hx. pose proof (Forall_inv_tail Huu) as Hvu. cbv beta in Hx.
  pose proof (NF_lowW Yl n) as HnJ. pose proof (lowW_length Yl n) as HlJ.
  rewrite SL in ETv, HokJ, HnJ, HlJ. rewrite SS in ETs. cbn [app] in ETv, HokJ, HnJ, HlJ, ETs.
  set (v' := vu ++ [pB; pA; pA]) in *.
  assert (Hv' : NF v') by (apply NF_app; split; [exact Hvu | repeat constructor]).
  assert (Elb : lastb (plo x) v' = O).
  { unfold v'. replace (vu ++ [pB; pA; pA]) with ((vu ++ [pB; pA]) ++ [pA]) by (rewrite <- app_assoc; reflexivity).
    apply lastb_snoc. }
  set (W0 := rpf f2 (plo x) v').
  assert (EW0 : W0 = rpu (plo x) v' ++ [pDp]) by (unfold W0; rewrite rpf_split, Elb; reflexivity).
  assert (Lv' : length v' = P).
  { cbn [length] in HlJ. rewrite length_app in HlJ. unfold v'. rewrite length_app. cbn [length] in HlJ |- *.
    unfold n in HlJ. clear - HlJ. lia. }
  assert (LW : length W0 = n) by (unfold W0; rewrite rpf_length, Lv'; reflexivity).
  assert (HokW : okW W0).
  { destruct (lowW_hi (n - j) j Ys) as [u Eu]. replace (n - j + j)%nat with n in Eu by (clear - Hjn; lia).
    assert (Lu : length u = (n - j)%nat).
    { pose proof (f_equal (@length ps) Eu) as L. rewrite length_app, !lowW_length in L. clear - L Hjn. lia. }
    destruct u as [|x' u]; [cbn [length] in Lu; clear - Lu Hjn; lia|].
    clear Ha Hb Hy CY WY. destruct j as [|m]; [clear - Hj1; lia|]. rewrite lowW_S in Eu, HB.
    set (y0 := pairOf ((Ys / p4 (S m)) mod 4)) in *. set (v2 := lowW Ys m) in *.
    cbn [w3B] in HB. cbv zeta in HB. apply andb_prop in HB as [Hokb Htv]. apply N.leb_le in Htv.
    rewrite SS in Eu. cbn [app] in Eu. injection Eu as Ex Ev'. subst x'. fold v' in Ev'.
    assert (Esp : rpu (plo x) v' = rpu (plo x) (u ++ [y0]) ++ rpu (plo y0) v2).
    { rewrite Ev'. replace (u ++ y0 :: v2) with ((u ++ [y0]) ++ v2) by (rewrite <- app_assoc; reflexivity).
      rewrite rpu_app, lastb_snoc. reflexivity. }
    rewrite EW0, Esp, <- app_assoc. apply okW_crit2; [apply NF_rpu | exact (okb_ok _ Hokb) |].
    pose proof (sD_NF_bnd _ (NF_rpu v' (plo x))) as B. rewrite rpu_length, Lv', Esp in B.
    rewrite app_assoc, sD_app. cbn [sD dlt].
    fold n in Htv. unfold n in Htv. clear - B Htv. gen4. lia. }
  set (h0 := N.of_nat (phi_ x)).
  assert (Hh0 : h0 = 0 \/ h0 = 1) by (unfold h0; destruct x; cbn; auto).
  assert (HL16 : 16 <= LpN P).
  { pose proof (p4_le_Lp P) as HL. assert (Hkp : p4 2 <= p4 P) by (apply N.pow_le_mono_r; [(clear; lia) | clear - HP; lia]).
    change (p4 2) with 16 in Hkp. clear - HL Hkp. gen4. lia. }
  assert (HfW : fzl W0 = true) by (rewrite EW0; apply fzl_Dp; apply NF_rpu).
  assert (HvW : 1 <= valW W0).
  { rewrite EW0. pose proof (lin3r4_law.valW_app_ge (rpu (plo x) v') [pDp] (NF_rpu _ _)) as B.
    rewrite rpu_length, Lv' in B. clear - B HP. lia. }
  set (wJ := x :: vu ++ [pA; pD; pD]) in *.
  apply (cert_exG P rho gbc c Yd 3 2 6 wJ h0 W0 HP Hr); try assumption.
  - clear; lia.
  - assert (HE : ESt n wJ (valW wJ))
      by (unfold ESt; split; [exact HokJ|]; split; [apply fzl_NF; exact HnJ|]; split; [exact HlJ|]; split; [unfold n; clear; lia|reflexivity]).
    destruct (ESt_facts _ _ _ HE) as (_ & _ & Hpsi). rewrite (nfrz_NF _ HnJ), ETv in Hpsi.
    fold n. unfold Yl in Hpsi. clear - Hpsi EYv Hg. lia.
  - intros s K Hps.
    assert (EwJ : wJ = (x :: vu ++ [pA; pD]) ++ [pD]).
    { unfold wJ. cbn [app]. rewrite <- app_assoc. reflexivity. }
    assert (HnJ2 : NF ((x :: vu ++ [pA; pD]) ++ [pD])) by (rewrite <- EwJ; exact HnJ).
    rewrite EwJ in Hps. rewrite (resume3 _ pD s K HnJ2 Hps). unfold h0. rewrite Nat2N.id.
    exact (head3 x vu Huu).
  - change (N.of_nat 6) with 6. clear - HL16. lia.
  - assert (HS0 : OSt n h0 W0 (valW W0 + offO n h0)).
    { unfold OSt. repeat split; try assumption. unfold n. clear. lia. }
    apply (tail_sharp P k0 j Y Hk0 Hkj Hn Hs0 Hodd Hsz Ha Hb _ h0 W0 _ HS0); [change (N.of_nat 6) with 6; clear - HL16; lia|].
    fold n. unfold W0 at 1. rewrite nfrz_f2.
    pose proof (Tv_f2 v' (plo x) (plo_le1 x Hx) Hv') as T1. fold W0 in T1.
    pose proof (Tv_rp v' (plo x) Hv' (plo_le1 x Hx)) as T2. pose proof (tdg_pl x Hx) as T3.
    cbn [Tv] in ETs. rewrite Lv' in T2, ETs. fold n in T2, ETs.
    pose proof (LpN_q P) as HLq. fold n in HLq.
    unfold hvO. rewrite (pow4_S n).
    fold Ys in EYs.
    set (Q := p4 n) in *. clearbody Q Ys.
    change (N.of_nat 6) with 6.
    clear - T1 T2 T3 ETs HLq EYs Hx Hh0 HL16 Hsz. unfold h0 in *.
    destruct x; cbn in Hx; try discriminate; cbn [phi_ plo tdg N.of_nat Pos.of_succ_nat] in *; lia.
Qed.
Definition winC (n k0 j k : nat) (y : N) : bool :=
  let M := p4 (S j) in
  let ea := (M - (2 * y + 2) mod M) mod M in let eb := (4 * ea + 8) mod M in
  Nat.leb 1 k0 && Nat.leb k0 j && Nat.leb (2 * k0 + j + 2) n && (8 * N.of_nat n + 7 <=? p4 k0)
  && crB4 n j ea && crB n j eb
  && (if y mod 4 =? 3 then
        let yl := (y + 1) mod M in crB4 n j yl && head1B k (lowW yl j) (8 * N.of_nat n)
      else
        let yl := (y + 3) mod M in
        (y mod 256 =? 189) && Nat.leb 3 j && crB4 n j yl && w3B (4 * N.of_nat n) (lowW (y - 1) j)).
Lemma mod_mod_mul Y a b : a <> 0 -> (Y mod (a * b)) mod a = Y mod a.
Proof. intro Ha. rewrite N.Div0.mod_mul_r, N.mul_comm, N.Div0.mod_add. apply N.Div0.mod_mod. Qed.
Theorem cert_numC_sharp P rho gbc c Yd Y k0 j k :
  (2 <= P)%nat -> rho <= LpN (S P) - 1 -> 4 <= gbc ->
  dsweep (VplN (S P)) tE = Some (Yd, tE, c) ->
  rts_eqb Yd (enc (lin3e1b_fastphi2.phiONW2 P (2 * lin3e0_fastphi.LpF P - 2))) = true ->
  (Z.of_N Y = psi (FE (S P) tE) rho - Z.of_N gbc + (4 * Z.of_nat (S P) + 8))%Z ->
  15 * Y < 44 * p4 (S P) -> winC (S P) k0 j k (Y mod p4 (S j)) = true ->
  exists ct sf inc, childChk P rho gbc ct = Some ((2 * P + 3)%nat, sf, 4%nat, inc, c) /\ sf <= 2 * LpN (2 * P + 3).
Proof.
  intros HP Hr Hg Ed EY EYv Hsz HW. unfold winC in HW. cbv zeta in HW.
  apply andb_prop in HW as [HW Hcase]. apply andb_prop in HW as [HW Hb]. apply andb_prop in HW as [HW Ha].
  apply andb_prop in HW as [HW Hs0]. apply andb_prop in HW as [HW Hn]. apply andb_prop in HW as [Hk0 Hkj].
  apply Nat.leb_le in Hk0, Hkj, Hn. apply N.leb_le in Hs0.
  pose proof (mod4_low Y j) as E4.
  destruct (N.eqb_spec ((Y mod p4 (S j)) mod 4) 3) as [E3|E3].
  - apply andb_prop in Hcase as [Hy HB]. rewrite E4 in E3.
    exact (cert_num1_sharp P rho gbc c Yd Y k0 j k HP Hr Hg Ed EY EYv Hsz E3 Hk0 Hkj Hn Hs0 Ha Hb Hy HB).
  - apply andb_prop in Hcase as [Hcase HB]. apply andb_prop in Hcase as [Hcase Hy].
    apply andb_prop in Hcase as [H189 Hj3]. apply N.eqb_eq in H189. apply Nat.leb_le in Hj3.
    assert (E256 : Y mod 256 = 189).
    { rewrite <- H189. symmetry.
      replace (p4 (S j)) with (256 * p4 (j - 3)).
      - apply mod_mod_mul. discriminate.
      - change 256 with (p4 4). rewrite <- p4_add. f_equal. f_equal. clear - Hj3. lia. }
    exact (cert_num3_sharp P rho gbc c Yd Y k0 j HP Hr Hg Ed EY EYv Hsz E256 Hj3 Hk0 Hkj Hn Hs0 Ha Hb Hy HB).
Qed.
Theorem cert_numC P rho gbc c Yd Y k0 j k :
  (2 <= P)%nat -> rho <= LpN (S P) - 1 -> 4 <= gbc ->
  dsweep (VplN (S P)) tE = Some (Yd, tE, c) ->
  rts_eqb Yd (enc (lin3e1b_fastphi2.phiONW2 P (2 * lin3e0_fastphi.LpF P - 2))) = true ->
  (Z.of_N Y = psi (FE (S P) tE) rho - Z.of_N gbc + (4 * Z.of_nat (S P) + 8))%Z ->
  2 * Y <= 5 * p4 (S P) -> winC (S P) k0 j k (Y mod p4 (S j)) = true ->
  exists ct sf inc, childChk P rho gbc ct = Some ((2 * P + 3)%nat, sf, 4%nat, inc, c) /\ sf <= 2 * LpN (2 * P + 3).
Proof.
  intros H1 H2 H3 H4 H5 H6 H7 H8. pose proof (p4_pos (S P)). exact (cert_numC_sharp P rho gbc c Yd Y k0 j k H1 H2 H3 H4 H5 H6 ltac:(clear - H7 H; lia) H8).
Qed.
Definition certC (P : nat) (rho gbc : N) (k0 j k : nat) : bool :=
  let n := S P in
  let Yz := (psi (FE n tE) rho - Z.of_N gbc + (4 * Z.of_nat n + 8))%Z in
  let Y := Z.to_N Yz in
  (Z.leb 0 Yz && Nat.leb 2 P && (rho <=? LpN n - 1) && (4 <=? gbc) && (2 * Y <=? 5 * p4 n) &&
   winC n k0 j k (Y mod p4 (S j)))%bool.
Theorem certC_ok P rho gbc k0 j k c Yd : certC P rho gbc k0 j k = true ->
  dsweep (VplN (S P)) tE = Some (Yd, tE, c) ->
  rts_eqb Yd (enc (lin3e1b_fastphi2.phiONW2 P (2 * lin3e0_fastphi.LpF P - 2))) = true ->
  exists ct sf inc, childChk P rho gbc ct = Some ((2 * P + 3)%nat, sf, 4%nat, inc, c) /\ sf <= 2 * LpN (2 * P + 3).
Proof.
  unfold certC. cbv zeta. intros H Ed EY.
  apply andb_prop in H as [H HWn]. apply andb_prop in H as [H Hsz]. apply andb_prop in H as [H Hg].
  apply andb_prop in H as [H Hr]. apply andb_prop in H as [H HP].
  apply N.leb_le in Hsz, Hg, Hr. apply Nat.leb_le in HP.
  apply (cert_numC P rho gbc c Yd (Z.to_N (psi (FE (S P) tE) rho - Z.of_N gbc + (4 * Z.of_nat (S P) + 8))) k0 j k HP Hr Hg Ed EY);
    [|exact Hsz|exact HWn].
  apply Z.leb_le in H. rewrite Z2N.id by exact H. ring.
Qed.
Theorem certC_dec P rho gbc k0 j k : debB P = true -> certC P rho gbc k0 j k = true ->
  exists ct sf inc, childChk P rho gbc ct = Some ((2 * P + 3)%nat, sf, 4%nat, inc, debc P) /\ sf <= 2 * LpN (2 * P + 3).
Proof. intros Hd H. destruct (debB_spec P Hd) as (Yd & Ed & EY). exact (certC_ok P rho gbc k0 j k _ Yd H Ed EY). Qed.
End lin3e28_cert.

Module lin3e28_merge.
Import lin3k_phi lin3b1_jump lin3r14_win lin3r20_round lin3r20_jumpc lin3s7_blk lin3e9_unit lin3e15_psi lin3e15_cross lin3e16_turn lin3e17_abs
 lin3e17_val lin3e17_valb lin3e19_step lin3e19_can lin3e22_climb lin3e22_aend lin3e27_merge lin3e28_crit lin3e28_cert.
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
      rewrite E in ED. pose proof (N.div_mod (T / 4) 4 ltac:(lia)) as D2. pose proof (N.mod_lt (T / 4) 4 ltac:(clear;lia)) as L2.
      pose proof (N.div_mod (T / 4 + 1) 4 ltac:(clear;lia)) as D3. rewrite ED, N.add_0_r in D3. (clear - D ED; lia). }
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
Theorem slope_ex p k0 jw s n G (T0 : N) Z0 :
  let q := S p in
  let hb := LpN q <? s in
  let rho := if hb then s - LpN q - 1 else s - 1 in
  let x := T0 in
  (2 <= k0)%nat -> (k0 <= jw)%nat -> (2 * k0 + jw <= p)%nat -> 4 * N.of_nat (2 * p + 1) + 7 <= p4 k0 ->
  1 <= rho -> rho < LpN q -> 6 <= G ->
  (Ev (blkN q rho) - Z.of_N (G - 2) = Z.of_N T0)%Z ->
  T0 mod 4 = 0 -> 8 * p4 p <= 15 * T0 -> T0 + 4 < p4 (S (S p)) ->
  landF q (Z.of_N T0) = Some Z0 ->
  (x / p4 jw) mod 4 <> 3 -> okW (lowW (4 * x) (jw + 1)) ->
  exists PE rhoE nE, mergeB q s n G (dtsN p) = Some (PE, rhoE, nE).
Proof.
  intros q hb rho x Hk0 Hkj Hp Hsz Hr1 Hr2 HG6 ET HT4 Floor HTlt EL0 Hdj Hwj.
  assert (Hp6 : (6 <= p)%nat) by (clear - HG6 Hdj Hk0 Hkj Hp x; lia).
  set (w := blkN q rho) in *.
  assert (Hw : okG w) by (apply blk_okG; exact Hr2).
  assert (Lw : length w = q) by apply blkN_length.
  assert (Iw : idx w = rho) by (apply idx_blkN; exact Hr2).
  pose proof (LpN_pos p) as HLp. pose proof (p4_pos p) as Hpp.
  assert (Epq : p4 (S p) = 4 * p4 p) by apply pow4_S.
  assert (Epm : p4 p = 4 * p4 (p - 1)).
  { replace p with (S (p - 1)) at 1 by (clear - HG6 Hdj Hp6 x; lia). apply pow4_S. }
  pose proof (p4_pos (p - 1)) as Hpm.
  set (T1 := 4 * T0 - 2 * p4 p).
  assert (HS : ClimbAt p (S p) T0 1 (p - 1) (S q) T1 /\ 8 * p4 (p - 1) <= 15 * T1).
  { unfold ClimbAt. replace (S (p - 1)) with p by (clear - Hp6; lia). change (p4 1) with 4. unfold T1, q.
    rewrite (pow4_S (S (S p))), (pow4_S (S p)), Epq. rewrite (pow4_S (S p)), Epq in HTlt.
    split; [split; [clear - Hp6; lia|split; [clear; lia|split; [|exists 1, 0]]]|]; clear - Floor HTlt Epm; lia. }
  destruct HS as [HS HL].
  assert (Hk0' : (1 <= k0)%nat) by (clear - Hk0;lia).
  assert (Hwj' : okW (lowW (p4 1 * x) (jw + 1))) by (change (p4 1) with 4; exact Hwj).
  destruct (climb_from p (S p) k0 jw 1 x Hk0' Hkj Hp ltac:(clear - Hp;lia) ltac:(clear - Hsz;lia) HT4 Hdj Hwj' 1 (p - 1) (S q) T1 HS HL ltac:(clear;lia) ltac:(clear -Hp Hkj Hk0;lia))
    as [HC (u0 & Hu0 & EZ)].
  assert (EA : absF q (Ev w) w G (dtsN p) = Some ((u0 ++ repCA (k0 - 1)) ++ [pB; pDp; pB], 2)).
  { assert (Ed : dtsN p = 6 * lin3e0_fastphi.LpF (p - 1) :: dtsN (p - 1)) by (replace p with (S (p - 1)) at 1 by (clear - Epm Floor HG6 HT4 Hdj Hp6 x; lia); reflexivity).
    rewrite Ed. rewrite lin3e0_fastphi.LpF_eq. cbn [absF].
    pose proof (LpN_pos (p - 1)) as HL1. pose proof (LpN_S (p - 1)) as HL2. replace (S (p - 1)) with p in HL2 by (clear - Epm Floor HG6 HT4 Hdj Hp6 x; lia).
    assert (B : ((6 <=? G) && (4 <=? 6 * LpN (p - 1)))%bool = true)
      by (apply andb_true_intro; split; apply N.leb_le; (first [clear - Epm Floor HG6 HL1 HT4 Hdj Hp6 x; lia | clear - HG6; lia | lia])).
    rewrite B. rewrite ET, EL0, <- EZ.
    pose proof (LpN_S (p - 2)) as HL3. replace (S (p - 2)) with (p - 1)%nat in HL3 by (clear -Hp6;lia). pose proof (LpN_pos (p - 2)) as HL4.
    apply absF_CL; [clear -Hp6;lia | clear -HL1 HL3 HL4;lia | | exact HC].
    pose proof (six_LpN (p - 1)) as E6. replace (S (p - 1)) with p in E6 by (clear -Hp6;lia).
    unfold T1. assert (Hge : 2 * p4 p <= 4 * T0) by (clear -Floor;lia).
    revert Hge E6 HL1 HL3 HL4. generalize (p4 p), T0, (LpN (p - 1)), (LpN (p - 2)). clear. intros. lia. }
  assert (Hq2 : (2 <= q)%nat) by (unfold q; clear -Hp Hk0 Hkj;lia).
  pose proof (absF_ok (dtsN p) q w G _ 2 Hq2 EA) as HA.
  assert (Hi1 : 1 <= idx w) by (rewrite Iw; exact Hr1).
  destruct (abs_run _ _ _ _ _ _ HA hb 0inf (N.to_nat n) 0inf Hw Lw Hq2 Hi1)
    as (KZ & LZ & IZ & EvZ & n1 & Q & _).
  rewrite dtsN_length in LZ. unfold q in LZ.
  assert (Hn1 : 62 <= N.of_nat n1).
  { apply (n1_big p k0 (N.to_nat n) n1 _ _ G Hk0 ltac:(clear -Hp Hk0 Hkj;lia) Hsz) with (2 := Q).
    pose proof (cellsW_le3 ((u0 ++ repCA (k0 - 1)) ++ [pB; pDp; pB])) as B. rewrite LZ in B.
    assert (Hnat:N.of_nat (S p + p) = N.of_nat (2 * p + 1)) by (clear;lia). clear -B Hnat;lia. }
  destruct (tail_run p k0 hb u0 n1 4100 0inf 0inf Hk0 Hsz Hu0 LZ Hn1 ltac:(clear;lia)) as (Hu & Lu & HE & _).
  destruct (okGS_complete _ HE) as (l & sl & EK).
  unfold mergeB. cbv zeta. rewrite lin3e0_fastphi.LpF_eq, blkFast_eq. fold q hb rho w.
  assert (Eb : ((2 <=? q)%nat && (1 <=? rho) && (rho <? LpN q))%bool = true).
  { apply andb_true_intro; split; [apply andb_true_intro; split|];
      [apply Nat.leb_le; exact Hq2 | apply N.leb_le; exact Hr1 | apply N.ltb_lt; exact Hr2]. }
  rewrite Eb, EA, (splitB_app _ Hu), EK.
  assert (EnA : n + cellsW w + absQ G (dtsN p) - cellsW ((u0 ++ repCA (k0 - 1)) ++ [pB; pDp; pB]) = N.of_nat n1)
    by (clear -Q;lia).
  rewrite EnA.
  assert (Bn : ((2 =? 2) && (62 <=? N.of_nat n1))%bool = true) by (apply andb_true_intro; split; [reflexivity | apply N.leb_le; exact Hn1]).
  rewrite Bn. eexists _, _, _. reflexivity.
Qed.
Lemma short_word W M T : (M<=W)%nat -> okW (lowW T W) -> okW (lowW T M).
Proof.
 intro L. induction L;[auto|]. intro H. exact (IHL (proj1 H)).
Qed.
Definition entryOK (W : nat) (T : N) := (T + 4) mod 64 = 32 /\ okW (lowW (T + 4) W).
Lemma entry_land M W (T:N) : (3<=M<=W)%nat -> T mod 4=0 -> T+4<p4 (S M) ->
 entryOK W T -> exists Z0, landF M (Z.of_N T)=Some Z0.
Proof.
 intros L H4 Hlt [H64 Ok0].
 pose proof (short_word W M (T+4) (proj2 L) Ok0) as HokT.
 pose proof (lin3e28_cert.lowW_split (T+4) (M-2) 2) as SP. replace (M-2+2)%nat with M in SP by lia.
 assert (E2:lowW (T+4) 2=[pB;pD]).
 { rewrite lin3r20_jumpc.lowW_mod. change (4^N.of_nat 3) with 64. rewrite H64. reflexivity. }
 rewrite E2 in SP. set (u:=lowW (4*((T+4)/p4 3)) (M-2)) in *.
 assert (Hu:NF u) by apply NF_lowW.
 rewrite SP in HokT.
 assert (HokE:okG (u++[pB;pDp])).
 { apply okW_okG. apply (okW_xfer 1 u Hu [pB;pD] [pB;pDp]);[lia|reflexivity|vm_compute;discriminate|exact HokT|].
   cbn. auto. }
 exists (u++[pC;pB;pB]). apply landF_ent;[lia|exact H4|exact Hlt|exact SP|exact HokE].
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
Lemma window_start ent p k0 jw (T0 dm : N) :
  dm < p4 (S (S jw)) -> T0 mod p4 (S (S jw)) = p4 (S (S jw)) - dm -> mwin ent p k0 jw dm = true ->
  (2 <= k0)%nat /\ (k0 <= jw)%nat /\ (2 * k0 + jw <= p)%nat /\ 4 * N.of_nat (2 * p + 1) + 7 <= p4 k0 /\
  T0 mod 4 = 0 /\ (T0 / p4 jw) mod 4 <> 3 /\ okW (lowW (4 * T0) (jw + 1)) /\
  (if ent then entryOK (S p) T0 else okW (lowW T0 (S p))).
Proof.
  intros Hdm Mod HW. unfold mwin in HW. cbv zeta in HW.
  set (M := p4 (S (S jw))) in *.
  apply andb_prop in HW as [HW Hwx]. apply andb_prop in HW as [HW Hdx]. apply andb_prop in HW as [HW Hent].
  apply andb_prop in HW as [HW Hd0]. apply andb_prop in HW as [HW Hd4]. apply andb_prop in HW as [HW Hsz].
  apply andb_prop in HW as [HW Hp]. apply andb_prop in HW as [Hk0 Hkj].
  apply Nat.leb_le in Hk0, Hkj, Hp. apply N.leb_le in Hsz. apply N.eqb_eq in Hd4.
  apply negb_true_iff, N.eqb_neq in Hd0, Hdx.
  assert (Et0:T0 mod M=(M-dm) mod M).
  { rewrite Mod,N.mod_small by (clear -Hd0 Hdm;lia). reflexivity. }
  assert (Et:ent=true -> (T0+4) mod M=(M+4-dm) mod M).
  { intros _. rewrite <- N.Div0.add_mod_idemp_l,Mod.
    replace (M-dm+4) with (M+4-dm) by (clear -Hdm;lia). reflexivity. }
  assert (Hd4':T0 mod 4=0).
  { assert (F:(T0 mod M) mod 4=T0 mod 4).
    { unfold M. rewrite pow4_S. apply mod_mod_mul. discriminate. }
    rewrite <-F,Mod. pose proof (N.div_mod dm 4 ltac:(clear;lia)) as A.
    rewrite Hd4,N.add_0_r in A. rewrite A. unfold M. rewrite pow4_S. apply sub_mod4.
    unfold M in Hdm. rewrite pow4_S in Hdm. clear -A Hdm. lia. }
  rewrite <- Et0 in Hdx,Hwx. unfold M in Hdx, Hwx.
  rewrite (digit_mod T0 jw (S (S jw)) ltac:(clear; lia)) in Hdx.
  assert (Hwj : okW (lowW (4 * T0) (jw + 1))).
  { apply okb_ok in Hwx. replace (jw + 1)%nat with (S jw) in * by (clear; lia).
    rewrite lin3r20_jumpc.lowW_mod in Hwx |- *. rewrite N.Div0.mul_mod_idemp_r in Hwx. exact Hwx. }
  assert (Hp' : (2 * k0 + jw <= p)%nat) by (clear - Hp; lia).
  assert (Hjq : (S jw <= S p)%nat) by (clear - Hp; lia).
  do 6 (split; [assumption|]). split; [exact Hwj|]. destruct ent.
  - apply andb_prop in Hent as [H64 Hcr]. apply N.eqb_eq in H64.
    rewrite <- (Et eq_refl) in H64, Hcr.
    destruct (crB4_spec _ _ _ Hcr) as [Hw1 Hc1]. unfold M in Hw1, Hc1. rewrite <- lin3r20_jumpc.lowW_mod in Hw1, Hc1.
    split; [|exact (okW_win (T0 + 4) (S p) (S jw) Hjq Hw1 Hc1)].
    rewrite <- H64. symmetry. unfold M. replace (p4 (S (S jw))) with (64 * p4 (jw - 1)).
    + apply mod_mod_mul. discriminate.
    + change 64 with (p4 3). rewrite <- p4_add. f_equal. f_equal. clear - Hk0 Hkj. lia.
  - rewrite <- Et0 in Hent.
    destruct (crB4_spec _ _ _ Hent) as [Hw1 Hc1]. unfold M in Hw1, Hc1. rewrite <- lin3r20_jumpc.lowW_mod in Hw1, Hc1.
    exact (okW_win T0 (S p) (S jw) Hjq Hw1 Hc1).
Qed.
Theorem slope_win ent p k0 jw s n G (T0 dm : N) :
  let q := S p in
  let hb := LpN q <? s in
  let rho := if hb then s - LpN q - 1 else s - 1 in
  1 <= rho -> rho < LpN q -> 6 <= G ->
  (Ev (blkN q rho) - Z.of_N (G - 2) = Z.of_N T0)%Z ->
  8*p4 p<=15*T0 -> T0+4<p4 (S (S p)) ->
  dm<p4 (S (S jw)) -> T0 mod p4 (S (S jw))=p4 (S (S jw))-dm ->
  mwin ent p k0 jw dm=true ->
  exists PE rhoE nE, mergeB q s n G (dtsN p) = Some (PE, rhoE, nE).
Proof.
  intros q hb rho Hr1 Hr2 HG6 ET Floor Top Hdm Mod HW.
  destruct (window_start _ _ _ _ _ _ Hdm Mod HW) as (Hk0 & Hkj & Hp & Hsz & Hd4 & Hdx & Hwj & Ok).
  assert (Z : exists Z0, landF q (Z.of_N T0) = Some Z0).
  { destruct ent; [exact (entry_land q q T0 ltac:(unfold q; clear - Hk0 Hp; lia) Hd4 Top Ok)|].
    eexists. apply landF_gen; [exact Hd4 | unfold q; clear - Top; lia | exact Ok]. }
  destruct Z as [Z0 Z]. exact (slope_ex p k0 jw s n G T0 Z0 Hk0 Hkj Hp Hsz Hr1 Hr2 HG6 ET Hd4 Floor Top Z Hdx Hwj).
Qed.
Theorem mergeG_win ent p k0 jw s n G (dl : N) :
  let q := S p in
  let hb := LpN q <? s in
  let rho := if hb then s - LpN q - 1 else s - 1 in
  1 <= rho -> rho < LpN q -> 6 <= G ->
  (Ev (blkN q rho) - Z.of_N (G - 2) = Z.of_N (2 * p4 (S p) - dl))%Z ->
  dl <= 6 * p4 p -> mwin ent p k0 jw (dl mod p4 (S (S jw))) = true ->
  exists PE rhoE nE, mergeB q s n G (dtsN p) = Some (PE, rhoE, nE).
Proof.
  intros q hb rho Hr1 Hr2 HG6 ET Hdl HW. pose proof HW as C. unfold mwin in C. cbv zeta in C.
  repeat match goal with H : (_ && _)%bool = true |- _ => apply andb_prop in H as [? ?] end.
  repeat match goal with H : (_ <=? _)%nat = true |- _ => apply Nat.leb_le in H end.
  match goal with H : negb (_ =? 0) = true |- _ => apply negb_true_iff, N.eqb_neq in H; rename H into D0 end.
  destruct (p4_div (S (S jw)) p ltac:(lia)) as [a Ea]. pose proof (p4_pos (S (S jw))) as HM. pose proof (p4_pos p) as Hpp.
  set (M := p4 (S (S jw))) in *. pose proof (N.div_mod dl M ltac:(clear - HM; lia)) as DM. pose proof (N.mod_lt dl M ltac:(clear - HM; lia)) as Hdm.
  apply (slope_win ent p k0 jw s n G (2 * p4 (S p) - dl) (dl mod M) Hr1 Hr2 HG6 ET); [| |exact Hdm| |exact HW];
    [rewrite pow4_S; clear - Hdl Hpp; lia | rewrite !pow4_S; clear - Hdl Hpp; lia |].
  fold M. set (dm := dl mod M) in *. set (b := dl / M) in *. clearbody dm b M. clear - Ea DM Hdm Hdl D0 HM.
  rewrite pow4_S, Ea in *. subst dl.
  replace (2 * (4 * (a * M)) - (M * b + dm)) with (M - dm + (8 * a - b - 1) * M) by nia.
  rewrite N.Div0.mod_add. apply N.mod_small. lia.
Qed.
Theorem mergeG_res ent p k0 jw s n G (K r c : Z) :
  let q := S p in
  let hb := LpN q <? s in
  let rho := if hb then s - LpN q - 1 else s - 1 in
  let D0 := (2 * 4 ^ Z.of_nat (S p) - (K + Cw q hb) + Z.of_N (6 * LpN p - 6))%Z in
  1 <= rho -> rho < LpN q -> 6 <= G ->
  (Z.of_N (bOf q s) + (6 * Z.of_N (LpN p) - 4 - Z.of_N G) = K - 4 * r)%Z ->
  (0 <= D0 + 4 * r <= 6 * 4 ^ Z.of_nat p)%Z -> (r mod 4 ^ Z.of_nat (S jw) = c)%Z ->
  mwin ent p k0 jw (Z.to_N ((D0 + 4 * c) mod 4 ^ Z.of_nat (S (S jw)))) = true ->
  exists PE rhoE nE, mergeB q s n G (dtsN p) = Some (PE, rhoE, nE).
Proof.
  intros q hb rho D0 Hr1 Hr2 HG6 Hb [Hd1 Hd2] Hres HW.
  pose proof (entry_Ev q s (Z.of_N (bOf q s)) 0 Hr1 Hr2 ltac:(clear; lia)) as EE. pose proof (LpN_pos p) as HLp. fold hb rho in EE.
  assert (EpN : Z.of_N (p4 p) = (4 ^ Z.of_nat p)%Z) by (rewrite N2Z.inj_pow, nat_N_Z; reflexivity).
  assert (EpN1 : Z.of_N (p4 (S p)) = (4 ^ Z.of_nat (S p))%Z) by (rewrite N2Z.inj_pow, nat_N_Z; reflexivity).
  assert (Hpz : (0 < 4 ^ Z.of_nat p)%Z) by (apply Z.pow_pos_nonneg; (clear;lia)).
  assert (Epz : (4 ^ Z.of_nat (S p) = 4 * 4 ^ Z.of_nat p)%Z) by (rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia; reflexivity).
  apply (mergeG_win ent p k0 jw s n G (Z.to_N (D0 + 4 * r)) Hr1 Hr2 HG6).
  - assert (GG : (Ev (blkN q rho) - Z.of_N (G - 2) = Z.of_N (2 * p4 (S p) - Z.to_N (D0 + 4 * r)))%Z).
    { rewrite EE. revert Hd1 Hd2 Hpz Epz EpN EpN1 Hb HG6 HLp. unfold D0.
      generalize (Cw q hb), (4 ^ Z.of_nat p)%Z, (4 ^ Z.of_nat (S p))%Z, (p4 p), (p4 (S p)), (bOf q s), (LpN p).
      clear. intros. lia. }
    exact GG.
  - revert Hd1 Hd2 EpN. generalize (D0 + 4 * r)%Z, (4 ^ Z.of_nat p)%Z, (p4 p). clear. intros. lia.
  - assert (Hm : (0 < 4 ^ Z.of_nat (S jw))%Z) by (apply Z.pow_pos_nonneg; (clear;lia)).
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
End lin3e28_merge.
