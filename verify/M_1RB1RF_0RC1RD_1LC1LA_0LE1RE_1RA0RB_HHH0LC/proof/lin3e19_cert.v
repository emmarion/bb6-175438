From L3 Require Import c2_to_c9_glue c4_to_r14_win d18_to_d26_hand d25_to_s5_absorb e0_to_e0_fastphi e19_to_e29_pass e1b_to_e1b_sim8 e22_aend_to_aend e9_to_e16_pi
 r_to_t_count.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require lin3k_phi lin3b1_jump lin3s7_blk lin3e19_can.
Import lin3t_round lin3k_phi lin3b1_jump lin3d31_child lin3m3_child lin3r13_psi lin3r14_win lin3s7_blk lin3r20_jumpc lin3e0_fastphi lin3e19_land lin3e19_head
 lin3e19_chain lin3e19_can.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
Local Open Scope N_scope.
(* Include the top bit in the value of the odd register. Doubling the
   ordinary register and adding this value always gives the same sum. *)
Lemma head_balance x v n : NF (x::v) -> length (x::v)=n ->
 Tv (rpf f0 (plo x) v) + hvO n (N.of_nat (phi_ x)) + 2*Tv (x::v) + 4 = 2*4^N.of_nat (S n).
Proof.
 intros F <-. pose proof (Forall_inv F) as X. cbv beta in X.
 pose proof (Tv_rp v (plo x) (Forall_inv_tail F) (plo_le1 x X)) as H.
 unfold hvO. cbn [length Tv]. rewrite (pow4_S (S (length v))).
 destruct x; try discriminate; cbn [plo phi_ tdg N.of_nat Pos.of_succ_nat] in *; lia.
Qed.
Lemma read_rpf h e a : e mod 4=0 -> a+2*e+4=4^N.of_nat (S (S h)) ->
 let x:=pairOf ((e/4^N.of_nat (S h)) mod 4) in
 let v:=lowW e h in
 rpf f0 (plo x) v=lowW a (S h) /\ Tv (rpf f0 (plo x) v)=a.
Proof.
 intros R E x v. set (w:=rpf f0 (plo x) v).
 pose proof (head_balance x v (S h) (NF_lowW e (S h)) (lowW_length e (S h))) as B. fold w in B.
 change (Tv (x::v)) with (Tv (lowW e (S h))) in B.
 rewrite (low_exact e (S h) R ltac:(clear - E;lia)) in B.
 assert (L:length w=S h) by (unfold w,v;rewrite rpf_length,lowW_length;reflexivity).
 pose proof (Tv_bnd w) as T. rewrite L in T.
 assert (A:Tv w=a).
 { unfold hvO in B. pose proof (phi_le1 x). destruct (phi_ x) as [|[|b]]; [| |lia]; cbn [N.of_nat Pos.of_succ_nat] in B;lia. }
 split;[|exact A]. rewrite <-A,<-L. symmetry. apply lin3e22_climb.lowW_Tv.
 apply NF_f0.
Qed.

Definition W0of (w : list ps) : list ps := match w with x :: v => rpf fK (plo x) v | [] => [] end.
Lemma lastb_snoc u : forall b y, lastb b (u ++ [y]) = plo y.
Proof. induction u as [|z u IH]; intros b y; [reflexivity|]. cbn [app lastb]. apply IH. Qed.
(* The shift couples the last digit of the unseen prefix to the first
   visible digit. After that digit the response depends only on the
   window. This holds for every choice of the final digit f. *)
Lemma rpf_window f b e h m : (S m<=h)%nat ->
 let y:=pairOf ((e/p4 (S m)) mod 4) in
 exists u, NF u /\ (length u+m=h)%nat /\
   rpf f b (lowW e h)=u++rpf f (plo y) (lowW e m).
Proof.
 intros H y. destruct (lowW_hi (h-S m) (S m) e) as [v V].
 replace (h-S m+S m)%nat with h in V by lia. rewrite lowW_S in V. fold y in V.
 exists (rpu b (v++[y])). split; [apply NF_rpu|]. split.
 - rewrite rpu_length,length_app. apply (f_equal (@length ps)) in V.
   rewrite length_app,lowW_length in V. cbn [length] in V |- *. rewrite lowW_length in V. lia.
 - rewrite V. replace (v++y::lowW e m) with ((v++[y])++lowW e m) by (rewrite <-app_assoc;reflexivity).
   rewrite rpf_app,lastb_snoc. reflexivity.
Qed.
Definition isAb (x : ps) : bool := match x with pA => true | _ => false end.
Definition w0okB (w : list ps) : bool := match w with z :: r => negb (isAb z) && okb (z :: r) | [] => false end.
Definition winB (n k0 j : nat) (y : N) : bool :=
  let M := p4 (S j) in let e := (M - (2 * y) mod M) mod M in
  (y mod 4 =? 0) && Nat.leb 1 k0 && Nat.leb k0 j && Nat.leb (2 * k0 + j + 2) n && (8 * N.of_nat n + 7 <=? p4 k0)
  && negb ((y / p4 j) mod 4 =? 3) && okb (lowW y j)
  && w0okB (W0of (lowW y j))
  && negb ((e / p4 j) mod 4 =? 3) && okb (lowW e j).
Lemma mod4_low Y j : (Y mod p4 (S j)) mod 4 = Y mod 4.
Proof. rewrite pow4_S, N.Div0.mod_mul_r, N.mul_comm, N.Div0.mod_add. apply N.Div0.mod_mod. Qed.
Lemma mod_neg x t M : M <> 0 -> (x + t) mod M = 0 -> x mod M = (M - t mod M) mod M.
Proof.
  intros HM H. pose proof (N.div_mod t M HM) as Dt. pose proof (N.mod_lt t M HM) as Lt.
  assert (E : x + t + (M - t mod M) = x + (t / M + 1) * M) by (clear - Dt HM Lt;nia).
  rewrite <- (N.Div0.mod_add x (t / M + 1) M), <- E, <- N.Div0.add_mod_idemp_l, H. reflexivity.
Qed.
Lemma okW_rpf f b e h j : (1<=j<=h)%nat ->
 w0okB (match lowW e j with x::v => rpf f (plo x) v | [] => [] end)=true ->
 4*N.of_nat (S h)+7<=p4 j -> okW (rpf f b (lowW e h)).
Proof.
 destruct j as [|m]; [lia|]. intros [M H] B D.
 destruct (rpf_window f b e h m H) as (u & F & L & E).
 rewrite lowW_S in B. cbv iota in B. rewrite E.
 set (w:=rpf f (plo (pairOf ((e/p4 (S m)) mod 4))) (lowW e m)) in *.
 assert (J:length w=S m) by (unfold w;rewrite rpf_length,lowW_length;reflexivity).
 destruct w as [|z r]; [discriminate|]. cbn [w0okB] in B. apply andb_prop in B as [Z O].
 apply okW_crit;[exact F|exact (okb_ok _ O)|intro G;subst z;discriminate|].
 pose proof (sD_bound (u++z::r)) as A. rewrite length_app,J in A.
 cbn [length] in J. replace (length r) with m by lia. lia.
Qed.
Theorem cert_numS P rho gbc c Yd Y k0 j :
  (2 <= P)%nat -> rho <= LpN (S P) - 1 -> 1 <= gbc ->
  dsweep (VplN (S P)) tE = Some (Yd, tE, c) ->
  rts_eqb Yd (enc (lin3e1b_fastphi2.phiONW2 P (2 * lin3e0_fastphi.LpF P - 2))) = true ->
  (Z.of_N Y = psi (FE (S P) tE) rho - Z.of_N gbc + (4 * Z.of_nat (S P) + 8))%Z ->
  2 * Y <= 5 * p4 (S P) -> winB (S P) k0 j (Y mod p4 (S j)) = true ->
  exists ct sf inc, childChk P rho gbc ct = Some ((2 * P + 3)%nat, sf, 4%nat, inc, c) /\ sf <= 2 * LpN (2 * P + 3) /\
  exists hf u, NF u /\ OSt (2 * P + 3) hf (u ++ [pC; pA; pC; pA; pDp]) sf.
Proof.
  intros HP Hr Hg Ed EY EYv Hsz HW.
  set (n := S P) in *. unfold winB in HW. cbv zeta in HW.
  repeat (apply andb_prop in HW as [HW ?]).
  match goal with
  | H1 : okb (lowW ((p4 (S j) - _) mod _) j) = true, H2 : negb (((p4 (S j) - _) mod _ / p4 j) mod 4 =? 3) = true,
    H3 : w0okB _ = true, H4 : okb (lowW (Y mod _) j) = true, H5 : negb ((Y mod _ / p4 j) mod 4 =? 3) = true,
    H6 : (_ <=? p4 k0) = true, H7 : Nat.leb (2 * k0 + j + 2) n = true, H8 : Nat.leb k0 j = true,
    H9 : Nat.leb 1 k0 = true |- _ =>
      rename H1 into We, H2 into De, H3 into W0b, H4 into WY, H5 into DY, H6 into Hs0, H7 into Hn, H8 into Hkj, H9 into Hk0
  end.
  apply N.eqb_eq in HW. apply Nat.leb_le in Hk0, Hkj, Hn. apply N.leb_le in Hs0.
  apply negb_true_iff, N.eqb_neq in DY, De.
  rewrite mod4_low in HW.
  rewrite <- lin3r20_jumpc.lowW_mod in WY, W0b. rewrite (digit_mod Y j (S j) (Nat.lt_succ_diag_r j)) in DY.
  assert (Hpj : p4 k0 <= p4 j) by (apply N.pow_le_mono_r; [(clear;lia) | clear - Hkj; lia]).
  assert (Hs4 : 4 * N.of_nat n + 7 <= p4 j) by (clear - Hs0 Hpj; lia).
  assert (Hjn : (S j <= n)%nat) by (clear - Hn; lia). assert (Hj1 : (1 <= j)%nat) by (clear - Hk0 Hkj; lia).
  assert (HYlt : Y < p4 (S n)) by (rewrite (pow4_S n); pose proof (p4_pos n); clear - Hsz H; lia).
  pose proof (low_exact Y n HW HYlt) as ETv.
  assert (Hjn' : (j <= n)%nat) by (clear - Hjn; lia).
  assert (HokJ : okW (lowW Y n)) by (apply (okW_low Y n j Hj1 Hjn' DY (okb_ok _ WY) Hs4)).
  assert (Hok0 : okW (W0of (lowW Y n))).
  { unfold n,W0of. rewrite lowW_S. cbv iota. apply (okW_rpf fK _ Y P j); [clear - Hj1 Hjn n;unfold n in *;lia|exact W0b|exact Hs4]. }
  pose proof (NF_lowW Y n) as HnJ. pose proof (lowW_length Y n) as HlJ.
  destruct (lowW Y n) as [|x v] eqn:EwJ; [cbn in HlJ; unfold n in HlJ; discriminate|].
  cbn [W0of] in Hok0.
  set (e1 := 6 * p4 n - 2 * Y).
  assert (Hlo : p4 n <= e1) by (unfold e1; clear - Hsz; lia).
  assert (Hhi : e1 < 2 * p4 (S n)) by (unfold e1; rewrite (pow4_S n); pose proof (p4_pos n) as Hp; clear - Hp; lia).
  assert (He4 : e1 mod 4 = 0).
  { unfold e1, n. rewrite (pow4_S P). pose proof (N.div_mod Y 4 ltac:(clear;lia)) as D. rewrite HW, N.add_0_r in D.
    rewrite D. generalize (Y / 4). intro y4. generalize (p4 P). intro pP.
    replace (6 * (4 * pP) - 2 * (4 * y4)) with (4 * (6 * pP) - 4 * (2 * y4)) by (clear; lia).
    rewrite <- N.mul_sub_distr_l, N.mul_comm. apply N.Div0.mod_mul. }
  assert (Em : e1 mod p4 (S j) = (p4 (S j) - (2 * (Y mod p4 (S j))) mod p4 (S j)) mod p4 (S j)).
  { rewrite N.Div0.mul_mod_idemp_r. apply mod_neg; [pose proof (p4_pos (S j)) as Hp; clear - Hp; lia|].
    unfold e1. replace (6 * p4 n - 2 * Y + 2 * Y) with (6 * p4 n) by (clear - Hsz; lia).
    destruct (p4_div (S j) n Hjn) as [cc ->]. rewrite N.mul_assoc. apply N.Div0.mod_mul. }
  rewrite <- Em in We, De. rewrite <- lin3r20_jumpc.lowW_mod in We. rewrite (digit_mod e1 j (S j) (Nat.lt_succ_diag_r j)) in De.
  destruct (lin3e22_climb.climb_ok n k0 j e1 Hk0 Hkj Hn Hs0 He4 De (okb_ok _ We) Hlo Hhi) as [Hok1 HC].
  destruct (dec_val n e1 He4 Hhi) as [Hh1 Ev1].
  assert (Hn' : NF (x :: v)) by exact HnJ.
  assert (HE : ESt n (x :: v) (valW (x :: v)))
    by (unfold ESt; split; [exact HokJ|]; split; [apply fzl_NF; exact HnJ|]; split; [exact HlJ|]; split; [unfold n; clear; lia|reflexivity]).
  destruct (ESt_facts _ _ _ HE) as (_ & _ & Hpsi). rewrite (nfrz_NF _ HnJ), ETv in Hpsi.
  assert (Epsi : (psi (FE (S P) tE) (valW (x :: v)) = psi (FE (S P) tE) rho - Z.of_N gbc)%Z).
  { fold n. clear - Hpsi EYv. lia. }
  apply (cert_exS P rho gbc c Yd x v HP Hr Hg Ed EY Hn' HokJ HlJ Epsi Hok0).
  assert (EG : gapsN (P - 1) ++ [6] = Gq (P - 1) :: Hq (P - 1)).
  { rewrite <- Hq_S. clear - HP. destruct P as [|P']; [exfalso; lia|].
    replace (S P' - 1)%nat with P' by lia. reflexivity. }
  rewrite EG.
  cbn [ChOK]. exists (hOf n e1), (lowW e1 n).
  split; [apply NF_lowW|]. split; [exact Hok1|]. split; [apply lowW_length|]. split; [exact Hh1|].
  pose proof (Forall_inv HnJ) as Hx. pose proof (Forall_inv_tail HnJ) as Hv. cbv beta in Hx.
  pose proof (lastb_le1 v (plo x) Hv (plo_le1 x Hx)) as Hk.
  pose proof (LpN_S (P - 1)) as HL1. replace (S (P - 1)) with P in HL1 by (clear - HP; lia). pose proof (LpN_pos (P - 1)) as HL0.
  split; [clear - Hk HL1 HL0; lia|].
  split; [|replace (n - 2)%nat with (P - 1)%nat in HC by (unfold n; clear; lia); exact HC].
  rewrite (nfrz_NF _ (NF_fK v (plo x))).
  pose proof (Tv_fK v (plo x) (plo_le1 x Hx) Hv) as T1.
  pose proof (head_balance x v n HnJ HlJ) as T2.
  rewrite ETv,pow4_S in T2. pose proof (LpN_q P) as HLq. fold n in HLq.
  assert (Ee1 : e1 = 6*p4 n-2*Y) by reflexivity.
  clearbody e1. clear - T1 T2 HLq Ev1 Hsz Ee1 Hk HL1 HL0. fold n. lia.
Qed.
Theorem cert_num P rho gbc c Yd Y k0 j :
  (2 <= P)%nat -> rho <= LpN (S P) - 1 -> 1 <= gbc ->
  dsweep (VplN (S P)) tE = Some (Yd, tE, c) ->
  rts_eqb Yd (enc (lin3e1b_fastphi2.phiONW2 P (2 * lin3e0_fastphi.LpF P - 2))) = true ->
  (Z.of_N Y = psi (FE (S P) tE) rho - Z.of_N gbc + (4 * Z.of_nat (S P) + 8))%Z ->
  2 * Y <= 5 * p4 (S P) -> winB (S P) k0 j (Y mod p4 (S j)) = true ->
  exists ct sf inc, childChk P rho gbc ct = Some ((2 * P + 3)%nat, sf, 4%nat, inc, c) /\ sf <= 2 * LpN (2 * P + 3).
Proof.
  intros H1 H2 H3 H4 H5 H6 H7 H8. destruct (cert_numS P rho gbc c Yd Y k0 j H1 H2 H3 H4 H5 H6 H7 H8) as (ct & sf & inc & E & L & _).
  exists ct, sf, inc. split; assumption.
Qed.
Definition debc (P : nat) : nat := match dsweep (VplN (S P)) tE with Some (_, _, c) => c | None => O end.
Definition debB (P : nat) : bool :=
  match dsweep (VplN (S P)) tE with
  | Some (Yd, tE, c) => rts_eqb Yd (enc (lin3e1b_fastphi2.phiONW2 P (2 * lin3e0_fastphi.LpF P - 2)))
  | _ => false end.
Lemma debB_spec P : debB P = true -> exists Yd, dsweep (VplN (S P)) tE = Some (Yd, tE, debc P) /\
  rts_eqb Yd (enc (lin3e1b_fastphi2.phiONW2 P (2 * lin3e0_fastphi.LpF P - 2))) = true.
Proof.
  unfold debB, debc. destruct (dsweep (VplN (S P)) tE) as [[[Yd [| | | |]] c0]|]; try discriminate.
  intro H. exists Yd. split; [reflexivity | exact H].
Qed.
