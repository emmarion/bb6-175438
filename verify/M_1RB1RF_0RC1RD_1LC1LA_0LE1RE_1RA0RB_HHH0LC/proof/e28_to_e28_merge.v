(* 5 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require Import c4_to_r14_win d0_to_e18_cycle d18_to_d26_hand d25_to_s5_absorb e0_to_e0_fastphi e15_to_e17_bval e17_to_e54_endl e19_to_e29_pass
 e1b_to_e1b_sim8 e22_aend_to_aend e28_to_xs8_can e9_to_e16_pi r_to_t_count.
From L3 Require lin3e19_cert lin3e9_inv.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope N_scope.

Module lin3r4_law.
Import lin3b1_jump lin3s7_blk.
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
Import lin3t_round lin3k_phi lin3b1_jump lin3d31_child lin3m3_child lin3r13_psi lin3r14_win lin3s7_blk lin3s7_cells lin3r20_jumpc lin3e0_fastphi lin3e19_land
 lin3e19_head lin3e19_step lin3e19_can lin3e19_cert lin3e28_head lin3e28_step lin3e28_crit lin3xs8_can.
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
(* Every window must fit its two companion reads, even when the
   last few digits of the original word need a marked landing. *)
Definition framed (n k j:nat) y :=
  let M:=p4 (S j) in let ea:=(M-(2*y+2) mod M) mod M in let eb:=(4*ea+8) mod M in
  (Nat.leb 1 k && Nat.leb k j) && (Nat.leb (2*k+j+2) n && (8*N.of_nat n+7<=?p4 k))
  && (crB4 n j ea && crB n j eb).
Definition gateT (Bt:nat->nat->N->bool) (n k0 j k:nat) y :=
  let yl:=(y+1) mod p4 (S j) in
  framed n k0 j y && (y mod 4=?3) && Bt n j yl && head1B k (lowW yl j) (8*N.of_nat n).

(* One child certificate for every kind of word: Ok says what the last digits must allow, Bt tests it on the lowest j digits, cert1 is the certificate for one such word.
   The ordinary words in cert_numC_sharp and the three tails of lin3zg_tail are its instances; 15Y < 44*4^n is the sharp size bound. *)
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
Theorem word_child P rho gbc c Yd Y k0 j k :
  (2 <= P)%nat -> rho <= LpN (S P) - 1 -> 4 <= gbc ->
  dsweep (VplN (S P)) tE = Some (Yd, tE, c) ->
  rts_eqb Yd (enc (lin3e1b_fastphi2.phiONW2 P (2 * lin3e0_fastphi.LpF P - 2))) = true ->
  (Z.of_N Y = psi (FE (S P) tE) rho - Z.of_N gbc + (4 * Z.of_nat (S P) + 8))%Z ->
  15 * Y < 44 * p4 (S P) -> gateT Bt (S P) k0 j k (Y mod p4 (S j)) = true ->
  exists ct sf inc, childChk P rho gbc ct = Some ((2 * P + 3)%nat, sf, 4%nat, inc, c) /\ sf <= 2 * LpN (2 * P + 3).
Proof.
  intros HP Hr Hg Ed EY EYv Hsz HW. unfold gateT,framed in HW. cbv zeta in HW.
  rewrite !andb_true_iff,!Nat.leb_le,N.leb_le,N.eqb_eq in HW.
  destruct HW as [[[ [ [[Hk0 Hkj] [Hn Hs0]] [Ha Hb] ] Hmod] Hy] HB].
  rewrite mod4_low in Hmod.
  set (M:=p4 (S j)) in *. set (y:=Y mod M) in *. set (yl:=(y+1) mod M) in *.
  set (n := S P) in *.
  assert (Hodd : Y mod 2 = 1) by (apply (odd_of_mod4 Y 3 Hmod); reflexivity).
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
  pose proof (low_exact Yl n Yl4 HYlt) as ETv.
  assert (Hjn' : (j <= n)%nat) by (clear - Hjn; lia).
  pose proof (Blow n j Yl Hjn' Hy) as HokJ.
  pose proof (NF_lowW Yl n) as HnJ. pose proof (lowW_length Yl n) as HlJ.
  set (x:=pairOf ((Yl/p4 n) mod 4)). set (v:=lowW Yl P).
  assert (Eu:lowW Yl n=x::v) by reflexivity. rewrite Eu in ETv,HokJ,HnJ,HlJ.
  destruct j as [|m]; [clear - Hj1;lia|]. rewrite lowW_S in HB.
  destruct (rpf_window f0 (plo x) Yl P m ltac:(unfold n in Hjn;clear - Hjn;lia)) as (u & Fu & Lu & Esp).
  set (y0 := pairOf ((Yl / p4 (S m)) mod 4)) in *. set (v2 := lowW Yl m) in *. fold v in Esp.
  cbn [head1B] in HB.
  destruct (rndK k (rpf f0 (plo y0) v2)) as [[[|z r] c0]|] eqn:EK; try discriminate.
  apply andb_prop in HB as [HB Hc]. apply andb_prop in HB as [HB HTv]. apply andb_prop in HB as [HB Hlen].
  apply andb_prop in HB as [HB Hnfz]. apply andb_prop in HB as [Hz Hokb].
  apply N.leb_le in Hc, Hz. apply N.eqb_eq in HTv. apply Nat.eqb_eq in Hlen.
  set (W0:=u++z::r).
  assert (HK:rndK k (rpf f0 (plo x) v)=Some (W0,c0)).
  { rewrite Esp. apply rndK_app; [exact Fu|exact EK]. }
  assert (Hzr : NF (z :: r)).
  { unfold NF. apply Forall_forall. rewrite forallb_forall in Hnfz. exact Hnfz. }
  assert (HnW:NF W0) by (apply NF_app;auto).
  assert (Lv2:length v2=m) by apply lowW_length.
  assert (LW:length W0=n) by (unfold W0,n;rewrite length_app;cbn [length];clear - Lu Hlen Lv2;lia).
  assert (HokW:okW W0).
  { refine (extend_window _ _ n _ Fu _ eq_refl (okb_ok _ Hokb) _).
    - unfold W0 in LW. rewrite length_app in LW. lia.
    - cbn [length]. clear - Hz. lia. }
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
    pose proof (head_balance x v n HnJ HlJ) as T. rewrite ETv,pow4_S in T.
    pose proof (LpN_q P) as Q. fold n in Q. fold h0 in T. unfold Yl in T.
    clear - ET0 T Q Hc8. lia.
Qed.
End Word.
Lemma lowW_split e a k : lowW e (a + k) = lowW (4 * (e / p4 (S k))) a ++ lowW e k.
Proof.
  induction a as [|a IH]; [reflexivity|]. cbn [Nat.add]. rewrite !lowW_S, IH. cbn [app]. f_equal. f_equal. f_equal.
  rewrite (pow4_S a), N.Div0.div_mul_cancel_l by lia.
  rewrite N.Div0.div_div. f_equal. rewrite <- p4_add. f_equal. lia.
Qed.
Lemma read_suffix x q r m h : (m<=h)%nat -> x=p4 (S m)*q+r -> r<p4 (S m) ->
 lowW x h=lowW (4*q) (h-m)++lowW r m.
Proof.
 intros H E R. replace h with (h-m+m)%nat at 1 by lia.
 rewrite lowW_split,(lin3r20_jumpc.lowW_mod _ m).
 now rewrite <-(N.div_unique _ _ _ _ R E),<-(N.mod_unique _ _ _ _ R E).
Qed.
(* Compare the translated suffixes directly. The cross-sum condition
   makes the quotient above them identical, also for negative offsets. *)
Lemma scale_suffix m d h x y r s :
 (m<=h)%nat -> x mod p4 (S m)=r -> y+p4 d*r=p4 d*x+s -> s<p4 (S (m+d)) ->
 slack_le (okGS (lowW r m)) (okGS (lowW s (m+d))) ->
 okW (lowW x h) -> okW (lowW y (h+d)).
Proof.
 intros H R T B D O. set (q:=x/p4 (S m)).
 pose proof (N.div_mod x (p4 (S m)) ltac:(pose proof (p4_pos (S m));lia)) as A.
 fold q in A. rewrite R in A.
 assert (E:y=p4 (S (m+d))*q+s).
 { rewrite A,N.mul_add_distr_l,N.mul_assoc in T.
   replace (S (m+d)) with (d+S m)%nat by lia. rewrite p4_add. clear - T;lia. }
 rewrite (read_suffix _ _ _ m h H A ltac:(rewrite <-R;apply N.mod_lt;pose proof (p4_pos (S m));lia)) in O.
 rewrite (read_suffix _ _ _ (m+d) (h+d) ltac:(lia) E B). replace (h+d-(m+d))%nat with (h-m)%nat by lia.
 exact (okW_swap _ _ _ (NF_lowW _ _) O D (fzl_NF _ (NF_lowW _ _))).
Qed.
Lemma mod_pred Y M : M <> 0 -> 1 <= Y mod M -> (Y - 1) mod M = Y mod M - 1.
Proof.
  intros HM H1. pose proof (N.div_mod Y M HM) as DM.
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
  { unfold Yl. rewrite (pow4_S n).
    assert (H16 : 16 <= p4 n).
    { replace n with (S (S (n - 2))) by (unfold n; clear - HP; lia). rewrite !pow4_S. pose proof (p4_pos (n - 2)) as Hq.
      revert Hq. generalize (p4 (n - 2)). clear. intros. lia. }
    clear - Hsz H16. gen4. lia. }
  assert (HYslt : Ys < p4 (S n)) by (unfold Ys, Yl in *; clear - HYlt; gen4; lia).
  fold Yl in Yl4. fold Ys in Ys4.
  pose proof (low_exact Yl n Yl4 HYlt) as ETv.
  pose proof (low_exact Ys n Ys4 HYslt) as ETs.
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
  { destruct j as [|m]; [lia|]. rewrite lowW_S in HB. cbn [w3B] in HB. cbv zeta in HB.
    apply andb_prop in HB as [Hokb Htv]. apply N.leb_le in Htv.
    destruct (rpf_window (fun _=>pDp) (plo x) Ys P m ltac:(unfold n in Hjn;clear - Hjn;lia)) as (u & Fu & _ & E).
    assert (Ev:lowW Ys P=v') by exact (f_equal (@tl ps) SS).
    rewrite Ev,!rpf_split in E. rewrite EW0,E in LW |- *.
    refine (extend_window _ _ n _ Fu _ eq_refl (okb_ok _ Hokb) Htv). rewrite length_app in LW;lia. }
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
    change (Tv (x::v')=Ys) in ETs.
    pose proof (head_balance x v' n (Forall_cons x Hx Hv') ltac:(cbn [length];rewrite Lv';reflexivity)) as T.
    rewrite ETs,pow4_S in T. fold h0 in T. pose proof (LpN_q P) as Q. fold n in Q.
    fold Ys in EYs. change (N.of_nat 6) with 6.
    clear - T1 T Q EYs HL16. lia.
Qed.
Definition winC (n k0 j k : nat) (y : N) : bool :=
  if y mod 4 =? 3 then gateT crB4 n k0 j k y else
  let yl:=(y+3) mod p4 (S j) in
  framed n k0 j y && ((y mod 256=?189) && Nat.leb 3 j && crB4 n j yl && w3B (4*N.of_nat n) (lowW (y-1) j)).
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
  intros HP Hr Hg Ed EY EYv Hsz HW. unfold winC in HW.
  destruct ((Y mod p4 (S j)) mod 4 =? 3).
  - (* Ordinary landing. *)
    revert HP Hr Hg Ed EY EYv Hsz HW. apply (word_child okW crB4).
    + intros n i e. unfold crB4. rewrite <- lin3r20_jumpc.lowW_mod. reflexivity.
    + intros n i e L H. destruct (crB4_spec _ _ _ H) as [A B]. exact (okW_win e n i L A B).
    + clear. intros P rho gbc c Yd kr ur w h0 W0 HP Hr Hg Ed EY Hn Hok Hl Epsi HI Hh0 Hok0 Hf0 Hl0 Hv0 Hur HC.
      apply (cert_exG P rho gbc c Yd 1 kr ur w h0 W0); try assumption; [lia| |].
      * assert (HE : ESt (S P) w (valW w)) by (unfold ESt; repeat split; [exact Hok|apply fzl_NF; exact Hn|exact Hl|lia]).
        destruct (ESt_facts _ _ _ HE) as (_ & _ & Hpsi). rewrite (nfrz_NF _ Hn) in Hpsi. change (N.of_nat 1) with 1. clear - Hpsi Epsi. lia.
      * intros s K Hps. rewrite (resume_bit _ s K 1 ltac:(lia) Hn Hps). exact HI.
  - unfold framed in HW. cbv zeta in HW.
    rewrite !andb_true_iff,!Nat.leb_le,N.leb_le,N.eqb_eq in HW.
    destruct HW as [ [ [[Hk0 Hkj] [Hn Hs0]] [Ha Hb] ] [[[H189 Hj3] Hy] HB] ].
    assert (E256 : Y mod 256 = 189).
    { rewrite <- H189. symmetry.
      replace (p4 (S j)) with (256 * p4 (j - 3)).
      - apply mod_mod_mul. discriminate.
      - change 256 with (p4 4). rewrite <- p4_add. f_equal. f_equal. clear - Hj3. lia. }
    exact (cert_num3_sharp P rho gbc c Yd Y k0 j HP Hr Hg Ed EY EYv Hsz E256 Hj3 Hk0 Hkj Hn Hs0 Ha Hb Hy HB).
Qed.
End lin3e28_cert.

Module lin3e510_bottom.
Import lin3k_phi lin3s7_blk lin3r20_jumpc lin3e9_inv lin3e19_head lin3e19_cert lin3e22_climb lin3e28_cert.
Lemma swapped y h c :
 (2<=h)%nat -> y mod 256=189 -> y<4^N.of_nat h ->
 let M:=4^N.of_nat (S h) in let a:=M-(2*y+2) in
 okW (lowW a h) -> a+c+7<=M ->
 w3B c (lowW (y-1) h)=true.
Proof.
 destruct h as [|h]; [lia|]. intros H R B M a O V.
 destruct (m189 y R) as (_ & _ & D & _ & _ & _ & Y).
 assert (A:a+2*(y-1)+4=M) by (unfold a,M;rewrite pow4_S;clear - B Y;lia).
 destruct (read_rpf h (y-1) a D A) as [E T]. rewrite <-E,rpf_split in O. rewrite rpf_split in T.
 rewrite lowW_S. cbn [w3B]. cbv zeta.
 set (z:=plo (pairOf (((y-1)/4^N.of_nat (S h)) mod 4))) in *.
 set (u:=rpu z (lowW (y-1) h)) in *.
 assert (W:okW (u++[pDp])).
 { refine (okW_swap u _ [pDp] (NF_rpu _ _) O _ eq_refl).
   destruct (lastb z (lowW (y-1) h));[split;discriminate|exact I]. }
 rewrite (okW_okb _ W). cbn [andb]. apply N.leb_le.
 assert (L:length u=h) by (unfold u;rewrite rpu_length,lowW_length;reflexivity).
 rewrite length_app,L. cbn [length]. rewrite Nat.add_1_r. fold M.
 rewrite Tv_app in T |- *. cbn [Tv length tdg] in T |- *. clear - T V. lia.
Qed.
End lin3e510_bottom.

Module lin3e510_cert.
Import lin3k_phi lin3s7_blk lin3r20_jumpc lin3e22_climb lin3e510_bottom lin3e28_crit lin3e28_cert.
Lemma second_ok a h : a mod 4=0 -> okW (lowW a h) -> okb (lowW (4*a+8) h)=true.
Proof.
 intros D W. apply okW_okb. apply (short_word (h+1) h _ ltac:(lia)).
 refine (scale_suffix 0 1 h a _ 0 8 (Nat.le_0_l _) D _ eq_refl ltac:(split;discriminate) W).
 change (4^N.of_nat 1) with 4. lia.
Qed.
Lemma framed_ok n k h y c :
 (1<=k<=h)%nat -> (2*k+h+2<=n)%nat -> 8*N.of_nat n+7<=4^N.of_nat k ->
 4*N.of_nat n+7<=2*y -> 8*y<4^N.of_nat (S h) -> c<=3 ->
 let M:=4^N.of_nat (S h) in let a:=M-(2*y+2) in
 a mod 4=0 -> okW (lowW a h) ->
 framed n k h y=true /\ (y+c) mod M=y+c /\ Tv (lowW (y+c) h)+4*N.of_nat n+7<=M.
Proof.
 intros K J S0 L U C M a A F. fold M in U.
 assert (B:a+2*y+2=M) by (unfold a;clear - L U;lia).
 assert (X:(4*a+8) mod M=M-8*y) by (symmetry;apply (N.mod_unique _ _ 3);clear - B L U;lia).
 pose proof (second_ok a h A F) as Q.
 pose proof (Tv_lowW a h) as Ta. pose proof (Tv_lowW (4*a+8) h) as Tb. pose proof (Tv_lowW (y+c) h) as Ty.
 fold M in Ta,Tb,Ty. rewrite X in Tb. rewrite (N.mod_small a M) in Ta by (clear - B;lia).
 assert (M3:(y+c) mod M=y+c) by (apply N.mod_small;clear - L U C;lia). rewrite M3 in Ty.
 split;[|split;[exact M3|clear - Ty L U C;lia]].
 unfold framed,crB4,crB. cbv zeta. fold M. rewrite (N.mod_small (2*y+2) M) by (clear - L U;lia). fold a.
 rewrite (N.mod_small a M) by (clear - B;lia). unfold M. rewrite <-(lowW_mod (4*a+8) h), (okW_okb _ F), Q. fold M.
 rewrite !andb_true_iff,!Nat.leb_le,!N.leb_le. clear - Ta Tb K J S0 B L U. repeat split;try reflexivity;lia.
Qed.
Lemma quarter y h : 8*y<4^N.of_nat (S h) -> (y+1) mod 4=0 -> (4^N.of_nat (S h)-(2*y+2)) mod 4=0 /\ y mod 4=3.
Proof.
 rewrite Nat2N.inj_succ,N.pow_succ_r'. intros U R. pose proof (N.div_mod (y+1) 4 ltac:(clear;lia)) as D. rewrite R in D.
 split;symmetry;[apply (N.mod_unique _ _ (4^N.of_nat h-2*((y+1)/4)))|apply (N.mod_unique _ _ ((y+1)/4-1))];clear - U D;lia.
Qed.
(* The ordinary and marked tests use the same head check. *)
Lemma quarter_gate (T:nat->nat->N->bool) e n k h y :
 (1<=k<=h)%nat -> (2*k+h+2<=n)%nat -> 8*N.of_nat n+7<=4^N.of_nat k ->
 4*N.of_nat n+7<=2*y -> 8*y<4^N.of_nat (S h) -> (y+1) mod 4=0 ->
 let M:=4^N.of_nat (S h) in okW (lowW (M-(2*y+2)) h) ->
 T n h (y+1)=true -> head1B e (lowW (y+1) h) (8*N.of_nat n)=true ->
 gateT T n k h e y=true.
Proof.
 intros K J S0 L U R M F G W. destruct (quarter y h U R) as [A Y].
 destruct (framed_ok n k h y 1 K J S0 L U ltac:(clear;lia) A F) as (P & E & _). unfold gateT. cbv zeta. rewrite P,E,Y,G,W. reflexivity.
Qed.
Lemma quarter_win e n k h y :
 (1<=k<=h)%nat -> (2*k+h+2<=n)%nat -> 8*N.of_nat n+7<=4^N.of_nat k ->
 4*N.of_nat n+7<=2*y -> 8*y<4^N.of_nat (S h) -> (y+1) mod 4=0 ->
 okW (lowW (4^N.of_nat (S h)-(2*y+2)) h) -> okW (lowW (y+1) h) -> head1B e (lowW (y+1) h) (8*N.of_nat n)=true ->
 winC n k h e y=true.
Proof.
 intros K J S0 L U R F G W. destruct (quarter y h U R) as [A Y].
 destruct (framed_ok n k h y 1 K J S0 L U ltac:(clear;lia) A F) as (P & E & V).
 unfold winC,gateT. cbv zeta. rewrite P,Y. change (3=?3) with true. cbv iota.
 unfold crB4. rewrite E,W,(okW_okb _ G),(proj2 (N.leb_le _ _) V). reflexivity.
Qed.
Theorem by_prices n k h y :
 (1<=k<=h)%nat -> (3<=h)%nat ->
 (2*k+h+2<=n)%nat -> 8*N.of_nat n+7<=4^N.of_nat k ->
 4*N.of_nat n+7<=2*y -> 8*y<4^N.of_nat (S h) -> y mod 256=189 ->
 let M:=4^N.of_nat (S h) in let a:=M-(2*y+2) in
 okW (lowW (y+3) h) -> okW (lowW a h) ->
 winC n k h 0 y=true.
Proof.
 intros K H J S0 L U R M a G F.
 assert (E:M=4*4^N.of_nat h) by (unfold M;rewrite Nat2N.inj_succ,N.pow_succ_r';reflexivity). fold M in U.
 pose proof (N.div_mod y 256 ltac:(clear;lia)) as D. rewrite R in D.
 assert (Y:y mod 4=1) by (symmetry;apply (N.mod_unique _ _ (64*(y/256)+47));clear - D;lia).
 assert (A:a mod 4=0) by (symmetry;apply (N.mod_unique _ _ (4^N.of_nat h-128*(y/256)-95));unfold a;clear - D E U;lia).
 pose proof (swapped y h (4*N.of_nat n) ltac:(clear - H;lia) R ltac:(clear - U E;lia) F ltac:(fold M;clear - U L;lia)) as W.
 destruct (framed_ok n k h y 3 K J S0 L U ltac:(clear;lia) A F) as (P & Z & V).
 unfold winC. cbv zeta. rewrite P,Y,R. change (1=?3) with false. cbv iota.
 unfold crB4. rewrite Z,W,(okW_okb _ G),(proj2 (N.leb_le _ _) V),(proj2 (Nat.leb_le 3 h) H). reflexivity.
Qed.
End lin3e510_cert.

Module lin3e28_merge.
Import lin3k_phi lin3b1_jump lin3r14_win lin3r20_round lin3r20_jumpc lin3s7_blk lin3e9_unit lin3e15_psi lin3e15_cross lin3e16_turn lin3e17_abs
 lin3e17_val lin3e17_valb lin3e19_step lin3e19_can lin3e22_climb lin3e22_aend lin3e27_merge lin3e28_crit lin3e28_cert.
Lemma okGS_snocA U : okGS (U ++ [pA]) = None.
Proof. induction U as [|x U IH]; [reflexivity|]. cbn [app okGS]. rewrite IH. reflexivity. Qed.
Lemma pairOf_D d : d < 4 -> pairOf d = pD -> d = 0.
Proof.
  intros Hd. unfold pairOf. destruct (N.eqb_spec d 0); [auto|]. destruct (N.eqb_spec d 1); [discriminate|].
  destruct (N.eqb_spec d 2); discriminate.
Qed.
Lemma landF_ent P T u : (2 <= P)%nat -> T mod 4 = 0 -> T + 4 < p4 (S P) -> lowW (T + 4) P = u ++ [pB; pD] ->
  okG (u ++ [pB; pDp]) -> landF P (Z.of_N T) = Some (u ++ [pC; pB; pB]).
Proof.
  intros HP H4 Hlt EW Hok. unfold landF. cbv zeta. rewrite !lin3z09_word.lowDigits_eq.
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
      rewrite E in ED.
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
  destruct (climb_entry p k0 jw q T0 Z0 ltac:(lia) Hp (le_n _) Hsz HT4 Hdj Hwj
    Floor ltac:(unfold q; clear - HTlt; lia) EL0) as [Run (u0 & Hu0 & EZ)].
  pose proof (Run w G _ HG6 ET) as EA. rewrite EZ in EA.
  assert (Hq2 : (2 <= q)%nat) by (unfold q; clear -Hp Hk0 Hkj;lia).
  pose proof (absF_ok (dtsN p) q w G _ 2 Hq2 EA) as HA.
  assert (Hi1 : 1 <= idx w) by (rewrite Iw; exact Hr1).
  destruct (abs_run _ _ _ _ _ _ HA hb 0inf (N.to_nat n) 0inf Hw Lw Hq2 Hi1)
    as (KZ & LZ & IZ & EvZ & n1 & Q & _).
  rewrite dtsN_length in LZ. unfold q in LZ.
  replace (2 * p + 1)%nat with (S p + p)%nat in Hsz by lia.
  pose proof (n1_big p k0 _ _ G n1 ltac:(lia) Hsz LZ ltac:(clear - Q; lia)) as Hn1.
  destruct (tail_run _ k0 hb u0 Hk0 Hsz Hu0 LZ) as (Hu & _ & HE & _).
  destruct (lin3s7_blk.okGS_complete _ HE) as (l & sl & EK).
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
Definition entryOK (W : nat) (T : N) := (T + 4) mod 64 = 32 /\ okW (lowW (T + 4) W).
Lemma entry_land M W (T:N) : (3<=M<=W)%nat -> T mod 4=0 -> T+4<p4 (S M) ->
 entryOK W T -> exists Z0, landF M (Z.of_N T)=Some Z0.
Proof.
 intros L H4 Hlt [H64 Ok0].
 pose proof (lin3e22_climb.short_word W M (T+4) (proj2 L) Ok0) as HokT.
 pose proof (lin3e28_cert.lowW_split (T+4) (M-2) 2) as SP. replace (M-2+2)%nat with M in SP by lia.
 assert (E2:lowW (T+4) 2=[pB;pD]).
 { rewrite lin3r20_jumpc.lowW_mod. change (4^N.of_nat 3) with 64. rewrite H64. reflexivity. }
 rewrite E2 in SP. set (u:=lowW (4*((T+4)/p4 3)) (M-2)) in *.
 assert (Hu:NF u) by apply NF_lowW.
 rewrite SP in HokT.
 assert (HokE:okG (u++[pB;pDp])).
 { apply (okG_swap _ [pB;pD] _ Hu (okW_okG _ HokT)). vm_compute; split; congruence. }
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
(* In a merge without an entry step the second word is the first
   word shifted by one digit and shortened to its previous width. *)
Lemma merge_low P k h X :
 (2<=k<=h)%nat -> (2*k+h+2<=P)%nat -> 4*N.of_nat (2*P+1)+7<=p4 k ->
 0<X -> X<p4 h -> X mod 4=0 -> okW (lowW X (S h)) ->
 mwin false P k h (p4 (S (S h))-X)=true.
Proof.
 intros K L B U V R O.
 assert (S4:okW (lowW (4*X) (h+1))).
 { apply (short_word (S h+1) (h+1) _ ltac:(lia)).
   change (okW (lowW (p4 1*X) (S h+1))). rewrite lowW_shift by exact R.
   exact (okW_snocD _ _ (NF_lowW _ _) O). }
 set (M:=p4 (S (S h))).
 assert (E:M=16*p4 h) by (unfold M;rewrite !pow4_S;lia).
 assert (D:(M-X) mod 4=0).
 { pose proof (N.div_mod X 4 ltac:(lia)) as A.
   replace (M-X) with ((4*p4 h-X/4)*4) by lia. apply N.Div0.mod_mul. }
 assert (F:p4 k<=p4 h) by (apply N.pow_le_mono_r;lia).
 unfold mwin. cbv zeta. fold M.
 replace ((M-(M-X)) mod M) with X by
   (replace (M-(M-X)) with X by lia; symmetry;apply N.mod_small;lia).
 unfold crB4. rewrite D,(okW_okb _ O),(okW_okb _ S4),low_exact by (fold M;lia).
 rewrite N.div_small by exact V. fold M.
 rewrite !andb_true_iff,!Nat.leb_le,!N.leb_le,!negb_true_iff,!N.eqb_neq.
 repeat split;try reflexivity;lia.
Qed.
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
