(* 11 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_d1_level2 b2_to_s3_walk c4_to_e30_gen c4_to_r14_win d0_to_e18_cycle d18_to_d26_hand d25_to_s5_absorb e0_to_e0_fastphi e17_to_e54_endl
 e19_to_e29_pass e22_aend_to_aend e22_to_e57_ev e35_to_e702_origin e9_to_e16_pi r_to_t_count.
From L3 Require lin3e36_ar lin3e36_deb.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e21_reg.
Import lin3s7_blk lin3e0_fastphi lin3e19_can lin3e21_pass lin3e21_res lin3e21_chk.
Local Open Scope N_scope.
Lemma p4_Zr a : Z.of_N (p4 a) = (4 ^ Z.of_nat a)%Z.
Proof. rewrite N2Z.inj_pow, nat_N_Z. reflexivity. Qed.
(* Each base-four digit contributes its high bit minus its low bit.
   Equivalently, alternate signs down the binary expansion. *)
Fixpoint bitExcess (p:positive) : Z :=
 match p with xH => -1 | xO q => -bitExcess q | xI q => -1-bitExcess q end%Z.
Definition exc (V:N) : Z := match V with N0 => 0%Z | Npos p => bitExcess p end.
Lemma exc_digit A d : d<4 -> exc (4*A+d)=(exc A+exc d)%Z.
Proof.
  intros H. assert (d=0 \/ d=1 \/ d=2 \/ d=3) by lia.
  destruct H0 as [->|[->|[->| ->]]]; destruct A as [|p]; try reflexivity;
    cbn [exc bitExcess N.mul N.add Pos.mul Pos.add]; lia.
Qed.
Theorem exc_add A B t : B < p4 t -> exc (A*p4 t+B)=(exc A+exc B)%Z.
Proof.
  revert B. induction t as [|t IH]; intros B HB.
  - change (p4 0) with 1 in *. replace B with 0 by lia. rewrite N.mul_1_r,N.add_0_r. change (exc 0) with 0%Z. lia.
  - rewrite pow4_S in HB |- *.
    pose proof (N.div_mod B 4 ltac:(lia)) as E. pose proof (N.mod_lt B 4 ltac:(lia)) as M.
    replace (A*(4*p4 t)+B) with (4*(A*p4 t+B/4)+B mod 4) by nia.
    rewrite exc_digit,IH by lia. rewrite <-Z.add_assoc,<-exc_digit by lia. now rewrite <- E.
Qed.
Lemma exc_3s t : exc (p4 t - 1) = 0%Z.
Proof.
  induction t as [|t IH]; [reflexivity|].
  replace (p4 (S t) - 1) with (3 * p4 t + (p4 t - 1)) by (rewrite pow4_S; pose proof (p4_pos t); lia).
  rewrite exc_add by (pose proof (p4_pos t); lia). rewrite IH. reflexivity.
Qed.
Lemma word_excess w : NF w -> Z.of_N (sD w) = (3 * Z.of_nat (length w) + exc (Tv w))%Z.
Proof.
  induction 1 as [|x w Hx _ IH]; [reflexivity|]. cbn [sD Tv length].
  rewrite exc_add by (pose proof (Tv_bnd w);lia).
  rewrite N2Z.inj_add,Nat2Z.inj_succ,IH.
  destruct x;try discriminate;cbn [dlt tdg exc bitExcess];lia.
Qed.
End lin3e21_reg.

Module lin3e36_cells.
Import lin3e19_can lin3e21_reg.
Local Open Scope N_scope.
Lemma exc_shift A t : exc (A * p4 t) = exc A.
Proof.
  pose proof (exc_add A 0 t ltac:(pose proof (p4_pos t); lia)) as H. rewrite N.add_0_r in H. rewrite H.
  change (exc 0) with 0%Z. lia.
Qed.
Lemma exc_c1 ka : (3 <= ka)%nat -> exc (120 * p4 ka + 347) = (-2)%Z.
Proof.
  intro H. destruct (Nat.eq_dec ka 3) as [->|H3]; [vm_compute; reflexivity|].
  destruct (Nat.eq_dec ka 4) as [->|H4]; [vm_compute; reflexivity|].
  replace ka with ((ka - 5) + 5)%nat by lia. rewrite p4_add.
  replace (120 * (p4 (ka - 5) * p4 5) + 347) with ((120 * p4 (ka - 5)) * p4 5 + 347) by lia.
  rewrite exc_add by (vm_compute; reflexivity). rewrite exc_shift. vm_compute. reflexivity.
Qed.
Lemma exc_m1 ka b : (3 <= ka)%nat -> b < 256 -> exc (48 * p4 ka + b) = exc b.
Proof.
  intros H Hb. replace ka with ((ka - 2) + 2)%nat by lia. rewrite p4_add.
  replace (48 * (p4 (ka - 2) * p4 2) + b) with ((3 * p4 (ka - 2)) * p4 4 + b) by (change (p4 4) with 256; change (p4 2) with 16; lia).
  rewrite exc_add by exact Hb.
  rewrite exc_shift. change (exc 3) with 0%Z. lia.
Qed.
End lin3e36_cells.

Module lin3e36_word.
Import lin3k_phi lin3b1_jump lin3s7_blk lin3r20_jumpc lin3e19_head lin3e19_can lin3e19_cert lin3e21_pass lin3e22_climb lin3e35_wok.
Local Open Scope N_scope.
Lemma rpf_altCD f t : forall m, rpf f 1 (alt pC pD t m) = alt lin3k_phi.pA pC (rpf f 1 t) m.
Proof. induction m as [|m IH]; [reflexivity|]. cbn [alt rpf phi_ plo mk]. rewrite IH. reflexivity. Qed.
Lemma Tv_top x v : (Tv (x :: v) / p4 (length (x :: v))) mod 4 = tdg x.
Proof.
  cbn [Tv length]. pose proof (lin3s7_blk.Tv_bnd v) as B.
  set (q := p4 (S (length v))) in *.
  replace (tdg x * q + Tv v) with (Tv v + tdg x * q) by lia.
  rewrite N.div_add by lia. rewrite (N.div_small (Tv v) q) by lia. rewrite N.add_0_l.
  apply N.mod_small. destruct x; cbn; lia.
Qed.
Lemma Tv_lt w : Tv w < p4 (S (length w)).
Proof. pose proof (lin3s7_blk.Tv_bnd w). lia. Qed.
Lemma passB_word P j w : NF w -> length w = j -> (1 <= j)%nat -> (j <= P)%nat -> 4 * N.of_nat (S P) + 7 <= p4 j ->
  tdg (hd pD w) <> 3 -> okb w = true -> w0okB (WRof w) = true -> passB P j (Tv w) = true.
Proof.
  intros Hn Hl H1 H2 H3 Ht Ho Hw. unfold passB. rewrite Tv_mod4. subst j. rewrite (lowW_Tv w Hn), Ho, Hw.
  rewrite (proj2 (Nat.leb_le _ _) H1), (proj2 (Nat.leb_le _ _) H2), (proj2 (N.leb_le _ _) H3).
  destruct w as [|x v]; [cbn in H1; lia|]. rewrite Tv_top. cbn [hd] in Ht.
  rewrite (proj2 (N.eqb_neq _ _) Ht). reflexivity.
Qed.
Lemma winB_word n k0 j w we : NF w -> length w = j -> (1 <= k0)%nat -> (k0 <= j)%nat -> (2 * k0 + j + 2 <= n)%nat ->
  8 * N.of_nat n + 7 <= p4 k0 -> tdg (hd pD w) <> 3 -> okb w = true -> w0okB (W0of w) = true ->
  NF we -> length we = j -> (p4 (S j) - (2 * Tv w) mod p4 (S j)) mod p4 (S j) = Tv we -> tdg (hd pD we) <> 3 -> okb we = true ->
  winB n k0 j (Tv w) = true.
Proof.
  intros Hn Hl H1 H2 H3 H4 Ht Ho Hw Hne Hle He Hte Hoe. unfold winB. cbv zeta. rewrite He, Tv_mod4.
  rewrite (proj2 (Nat.leb_le _ _) H1), (proj2 (Nat.leb_le _ _) H2), (proj2 (Nat.leb_le _ _) H3), (proj2 (N.leb_le _ _) H4).
  assert (Hj : (1 <= j)%nat) by (clear - H1 H2; lia). subst j.
  replace (lowW (Tv we) (length w)) with we by (rewrite <- Hle; symmetry; apply lowW_Tv; exact Hne).
  rewrite (lowW_Tv w Hn), Ho, Hw, Hoe.
  destruct w as [|x v]; [cbn in Hj; lia|]. destruct we as [|xe ve]; [cbn in Hle; (clear - Hle; lia)|].
  rewrite Tv_top. rewrite <- Hle, Tv_top. cbn [hd] in Ht, Hte.
  rewrite (proj2 (N.eqb_neq _ _) Ht), (proj2 (N.eqb_neq _ _) Hte). reflexivity.
Qed.
Definition wYK (od : bool) (p : nat) : list ps := (if od then [pB; pB] else [pC; lin3k_phi.pA; pD]) ++ alt pC pD [] p.
Definition wRK (od : bool) (p : nat) : list ps := (if od then [pB] else [pD; pC]) ++ alt lin3k_phi.pA pC [pB] p.
Definition wEK (od : bool) (p : nat) : list ps := (if od then [pB] else [pD; pC]) ++ alt lin3k_phi.pA pC [lin3k_phi.pA; pB; pD] (p - 1).
Definition jW (od : bool) (p : nat) : nat := if od then (2 * p + 2)%nat else (2 * p + 3)%nat.
Lemma wY_len od p : length (wYK od p) = jW od p.
Proof. unfold wYK, jW. rewrite length_app, alt_len. destruct od; cbn [length]; lia. Qed.
Lemma wE_len od p : (1 <= p)%nat -> length (wEK od p) = jW od p.
Proof. intro H. unfold wEK, jW. rewrite length_app, alt_len. destruct od; cbn [length]; lia. Qed.
Lemma wY_NF od p : NF (wYK od p).
Proof. unfold wYK. apply NF_app. split; [destruct od; repeat constructor|]. apply alt_NF; try reflexivity. constructor. Qed.
Lemma wE_NF od p : NF (wEK od p).
Proof. unfold wEK. apply NF_app. split; [destruct od; repeat constructor|]. apply alt_NF; try reflexivity. repeat constructor. Qed.
Lemma wY_hd od p : tdg (hd pD (wYK od p)) <> 3.
Proof. destruct od; cbn; lia. Qed.
Lemma wE_hd od p : tdg (hd pD (wEK od p)) <> 3.
Proof. destruct od; cbn; lia. Qed.
Lemma window_ok w : gdb w = true -> okb w = true.
Proof. intro G. exact (proj2 (proj2 (gdb_ok _ G))). Qed.
Lemma wY_ok od p : okb (wYK od p) = true.
Proof. apply window_ok. unfold wYK. destruct od; cbn [app gdb]; rewrite gdb_alt by reflexivity; reflexivity. Qed.
Lemma wR_ok od p : okb (wRK od p) = true.
Proof. apply window_ok. unfold wRK. destruct od; cbn [app gdb]; rewrite gdb_alt by reflexivity; reflexivity. Qed.
Lemma wE_ok od p : okb (wEK od p) = true.
Proof. apply window_ok. unfold wEK. destruct od; cbn [app gdb]; rewrite gdb_alt by reflexivity; reflexivity. Qed.
Lemma wY_WR od p : WRof (wYK od p) = wRK od p.
Proof. unfold wYK, wRK, WRof. destruct od; cbn [app rpf phi_ plo mk]; rewrite rpf_altCD; reflexivity. Qed.
Lemma wY_W0 od p : W0of (wYK od p) = wRK od p.
Proof. unfold wYK, wRK, W0of. destruct od; cbn [app rpf phi_ plo mk]; rewrite rpf_altCD; reflexivity. Qed.
Lemma wR_w0 od p : w0okB (wRK od p) = true.
Proof. pose proof (wR_ok od p) as H. unfold wRK in *. destruct od; cbn [app w0okB isAb negb andb] in *; exact H. Qed.
Lemma wY_Tv od p : 15 * Tv (wYK od p) + 16 = (if od then 616 else 1696) * p4 (2 * p).
Proof.
  unfold wYK. rewrite <-(N.add_0_r ((if od then 616 else 1696) * p4 (2 * p))).
  apply alt_Tv; [destruct od;reflexivity|reflexivity].
Qed.
Lemma wE_Tv od p : (1 <= p)%nat -> 15 * Tv (wEK od p) = (if od then 688 else 448) * p4 (2 * p) + 32.
Proof.
  intro Hp. unfold wEK.
  replace (2 * p)%nat with (2 + 2 * (p-1))%nat by lia.
  rewrite Nat2N.inj_add, N.pow_add_r, N.mul_assoc, <-(N.add_0_r (15 * _)).
  apply alt_Tv; [destruct od;reflexivity|reflexivity].
Qed.
Lemma jW_M od p : p4 (S (jW od p)) = (if od then 64 else 256) * p4 (2 * p).
Proof.
  unfold jW. destruct od; rewrite pow4_S, Nat2N.inj_add, N.pow_add_r;
    change (p4 2) with 16 || change (p4 3) with 64; ring.
Qed.
Lemma wE_neg od p : (1 <= p)%nat ->
  (p4 (S (jW od p)) - (2 * Tv (wYK od p)) mod p4 (S (jW od p))) mod p4 (S (jW od p)) = Tv (wEK od p).
Proof.
  intro Hp. pose proof (wY_Tv od p) as TY. pose proof (wE_Tv od p Hp) as TE. rewrite jW_M.
  assert (Hv : 16 <= p4 (2 * p)).
  { replace (2 * p)%nat with (2 + (2 * p - 2))%nat by lia. rewrite p4_add. change (p4 2) with 16.
    pose proof (p4_pos (2 * p - 2)). lia. }
  revert TY TE Hv. generalize (Tv (wYK od p)), (Tv (wEK od p)), (p4 (2 * p)). intros y e v TY TE Hv.
  destruct od.
  - assert (E1 : (2 * y) mod (64 * v) = 2 * y - 64 * v).
    { symmetry. apply (N.mod_unique _ _ 1); lia. }
    rewrite E1. replace (64 * v - (2 * y - 64 * v)) with e by (clear - TY TE;lia). apply N.mod_small. clear - TE;lia.
  - assert (E1 : (2 * y) mod (256 * v) = 2 * y) by (apply N.mod_small; lia).
    rewrite E1. replace (256 * v - 2 * y) with e by (clear - TY TE;lia). apply N.mod_small. clear - TE;lia.
Qed.
Theorem pass_wY od p P : (1 <= p)%nat -> (jW od p <= P)%nat -> 4 * N.of_nat (S P) + 7 <= p4 (jW od p) ->
  passB P (jW od p) (Tv (wYK od p)) = true.
Proof.
  intros Hp H1 H2. apply passB_word; try assumption.
  - apply wY_NF. - apply wY_len. - unfold jW; destruct od; lia. - apply wY_hd. - apply wY_ok.
  - rewrite wY_WR. apply wR_w0.
Qed.
Theorem win_wY od p n k0 : (1 <= p)%nat -> (1 <= k0)%nat -> (k0 <= jW od p)%nat -> (2 * k0 + jW od p + 2 <= n)%nat ->
  8 * N.of_nat n + 7 <= p4 k0 -> winB n k0 (jW od p) (Tv (wYK od p)) = true.
Proof.
  intros Hp H1 H2 H3 H4. apply (winB_word n k0 _ _ (wEK od p)); try assumption.
  - apply wY_NF. - apply wY_len. - apply wY_hd. - apply wY_ok. - rewrite wY_W0. apply wR_w0.
  - apply wE_NF. - apply wE_len; exact Hp. - apply wE_neg; exact Hp. - apply wE_hd. - apply wE_ok.
Qed.
End lin3e36_word.

Module lin3e36_res.
Import lin3b1_jump lin3s7_blk lin3e19_can lin3e19_cert lin3e21_pass lin3e21_res lin3e21_chk lin3e21_reg lin3e35_kap lin3e35_cst lin3e35_hcr
 lin3e36_word lin3e36_cells lin3e36_ar.
Local Open Scope N_scope.
Notation WK ka := (2 ^ N.of_nat (PbK ka)).
Definition uK (ka : nat) : N := 4 ^ N.of_nat ka.
Definition cK (ka : nat) : N := 348 + 120 * uK ka.
Fixpoint Pat (d : N) (k : nat) : N := match k with O => 0 | S k' => 16 * Pat d k' + d end.
Definition Ai := Pat 3.
Definition GK (ka i : nat) : N := 2 * cK ka * WK ka * 16 ^ N.of_nat i + cK ka * Ai i + 61 - (2 * WK ka + 29 * lK ka).
Definition i0K (ka : nat) : nat := (ka / 2 + 2)%nat.
Definition kcK (ka : nat) : Z :=
  (7 * Z.of_nat (P0K ka) + 15 - (if Nat.odd ka then Z.of_nat ((ka - 3) / 2) else Z.of_nat (ka / 2)))%Z.
Definition wK (ka : nat) : nat := N.to_nat (46 * LpN (ka - 2) + 14).
Definition kaP (od : bool) (n : nat) : nat := if od then (2 * n + 3)%nat else (2 * n + 4)%nat.
Lemma ka_cases ka : (3 <= ka)%nat -> exists od n, ka = kaP od n.
Proof.
  intro H. destruct (Nat.Even_or_Odd ka) as [[m Hm]|[m Hm]].
  - exists false, (m - 2)%nat. unfold kaP. lia.
  - exists true, (m - 1)%nat. unfold kaP. lia.
Qed.
Lemma odd_P od n : Nat.odd (kaP od n) = od.
Proof.
  destruct od; unfold kaP.
  - apply Nat.odd_spec. exists (n + 1)%nat. lia.
  - rewrite <- Nat.negb_even. replace (Nat.even (2 * n + 4)) with true; [reflexivity|].
    symmetry. apply Nat.even_spec. exists (n + 2)%nat. lia.
Qed.
Lemma i0_P od n : i0K (kaP od n) = if od then (n + 3)%nat else (n + 4)%nat.
Proof.
  unfold i0K. destruct od.
  - replace (kaP true n / 2)%nat with (n + 1)%nat; [lia|]. unfold kaP. apply (Nat.div_unique _ _ _ 1%nat); lia.
  - replace (kaP false n / 2)%nat with (n + 2)%nat; [lia|]. unfold kaP. apply (Nat.div_unique _ _ _ 0%nat); lia.
Qed.
Lemma kc_P od n : kcK (kaP od n) = (7 * Z.of_nat (P0K (kaP od n)) + 15 + (if od then - Z.of_nat n else - 2 - Z.of_nat n))%Z.
Proof.
  unfold kcK. rewrite odd_P. destruct od.
  - replace ((kaP true n - 3) / 2)%nat with n; [lia|]. unfold kaP. apply (Nat.div_unique _ _ _ 0%nat); lia.
  - replace (kaP false n / 2)%nat with (n + 2)%nat; [lia|]. unfold kaP. apply (Nat.div_unique _ _ _ 0%nat); lia.
Qed.
Lemma pow16_4 i : 16 ^ N.of_nat i = p4 (2 * i).
Proof. replace 16 with (N.pow 4 2) by reflexivity. rewrite <- N.pow_mul_r. f_equal. lia. Qed.
Lemma pow4_2 a : p4 a = 2 ^ N.of_nat (2 * a).
Proof. replace 4 with (N.pow 2 2) at 1 by reflexivity. rewrite <- N.pow_mul_r. f_equal. lia. Qed.
Notation p16 k := (16 ^ N.of_nat k).
Lemma p16_S k : p16 (S k) = 16 * p16 k.
Proof. rewrite Nat2N.inj_succ, N.pow_succ_r'. reflexivity. Qed.
Lemma p16_pos k : 1 <= p16 k.
Proof. pose proof (N.pow_nonzero 16 (N.of_nat k) ltac:(lia)). lia. Qed.
Lemma p16_add a b : p16 (a + b) = p16 a * p16 b.
Proof. rewrite Nat2N.inj_add, N.pow_add_r. reflexivity. Qed.
Lemma exc_16 A B k : B < p16 k -> exc (A * p16 k + B) = (exc A + exc B)%Z.
Proof. intro H. rewrite pow16_4 in *. apply exc_add. exact H. Qed.
Lemma exc_16' A B : B < 16 -> exc (16 * A + B) = (exc A + exc B)%Z.
Proof. intro H. pose proof (exc_16 A B 1 H) as E. change (p16 1) with 16 in E. rewrite <- E. f_equal. lia. Qed.
Lemma Pat_eq d k : 15 * Pat d k + d = d * p16 k.
Proof. induction k as [|k IH]; [cbn; lia|]. cbn [Pat]. rewrite p16_S. lia. Qed.
Lemma Pat_lt d k : d < 16 -> Pat d k < p16 k.
Proof. intro H. pose proof (Pat_eq d k). pose proof (p16_pos k). nia. Qed.
Lemma Pat_app d a b : Pat d (a + b) = Pat d a * p16 b + Pat d b.
Proof.
  induction b as [|b IH]; [rewrite Nat.add_0_r; cbn; lia|].
  rewrite Nat.add_succ_r. cbn [Pat]. rewrite IH, p16_S. lia.
Qed.
Lemma exc_Pat d k : d < 16 -> exc (Pat d k) = (exc d * Z.of_nat k)%Z.
Proof.
  intro D. induction k as [|k IH]; [rewrite Z.mul_0_r; reflexivity|].
  cbn [Pat]. rewrite (exc_16' _ _ D), IH, Nat2Z.inj_succ. ring.
Qed.
Lemma Ai_5 i : 5 * Ai i + 1 = p16 i.
Proof. unfold Ai. pose proof (Pat_eq 3 i). lia. Qed.
Lemma u_P (od : bool) n : p4 (2 * (n + 2)) = (if od then 4 else 1) * uK (kaP od n).
Proof.
  unfold uK, kaP. destruct od.
  - replace (2 * (n + 2))%nat with (S (2 * n + 3)) by lia. rewrite pow4_S. reflexivity.
  - replace (2 * (n + 2))%nat with (2 * n + 4)%nat by lia. lia.
Qed.
Lemma E0_P (od : bool) n : 16 ^ N.of_nat (i0K (kaP od n)) = 64 * (if od then 1 else 4) * uK (kaP od n).
Proof.
  rewrite i0_P, pow16_4. unfold uK, kaP. destruct od.
  - replace (2 * (n + 3))%nat with (3 + (2 * n + 3))%nat by lia. rewrite p4_add. change (p4 3) with 64. lia.
  - replace (2 * (n + 4))%nat with (4 + (2 * n + 4))%nat by lia. rewrite p4_add. change (p4 4) with 256. lia.
Qed.
Lemma M_u ka : p4 (S (ka + 3)) = 256 * uK ka.
Proof. unfold uK. replace (S (ka + 3)) with (4 + ka)%nat by lia. rewrite p4_add. reflexivity. Qed.
Lemma jW_P (od : bool) n : jW od (n + 2) = (kaP od n + 3)%nat.
Proof. unfold jW, kaP. destruct od; lia. Qed.
Section Kappa.
Variable ka : nat.
Hypothesis Hk : (3 <= ka)%nat.
Let P := P0K ka.
Let l := Z.of_N (lK ka).
Let W := Z.of_N (WK ka).
Lemma lK_ge : 21 <= lK ka.
Proof.
  unfold lK. replace (ka - 1)%nat with ((ka - 3) + 2)%nat by lia. generalize (ka - 3)%nat. intro a.
  induction a as [|a IH]; [cbn; lia|]. cbn [Nat.add]. rewrite LpN_S. lia.
Qed.
Lemma lK_lin : 4 * N.of_nat ka <= lK ka + 3.
Proof. unfold lK. pose proof (LpN_lin (ka - 1)). lia. Qed.
Lemma Pb_val : N.of_nat (PbK ka) = 23 * lK ka + 5.
Proof. unfold PbK, P0K. lia. Qed.
Lemma Pb_w : PbK ka = (2 * wK ka)%nat.
Proof.
  apply Nat2N.inj. rewrite Pb_val. unfold wK, lK. replace (ka - 1)%nat with (S (ka - 2)) by lia. rewrite LpN_S. lia.
Qed.
Lemma W_sq : p4 (PbK ka) = WK ka * WK ka.
Proof. rewrite pow4_2, <- N.pow_add_r. f_equal. lia. Qed.
Lemma W_w : p4 (S (wK ka)) = 4 * WK ka.
Proof. rewrite pow4_S, pow4_2, <- Pb_w. reflexivity. Qed.
Lemma W_M : exists W', WK ka = p4 (S (ka + 3)) * W'.
Proof.
  pose proof Pb_val as E. pose proof lK_lin as L.
  exists (2 ^ N.of_nat (PbK ka - 2 * S (ka + 3))). rewrite pow4_2, <- N.pow_add_r. f_equal. lia.
Qed.
Lemma W_sz x : (4 * x + 2 * ka + 8 <= PbK ka)%nat -> 256 * (uK ka * 16 ^ N.of_nat x) <= WK ka.
Proof.
  intro H. unfold uK. rewrite pow16_4, !pow4_2. change 256 with (2 ^ 8). rewrite <- !N.pow_add_r.
  apply N.pow_le_mono_r; lia.
Qed.
Lemma u_W : uK ka <= WK ka.
Proof.
  pose proof Pb_val as E. pose proof lK_lin as L. unfold uK. rewrite pow4_2. apply N.pow_le_mono_r; lia.
Qed.
Lemma uZ : Z.of_N (uK ka) = (3 * l + 1)%Z.
Proof. unfold uK, l. rewrite <- (lK_4 ka ltac:(lia)). lia. Qed.
Lemma lZ : (21 <= l)%Z.
Proof. unfold l. pose proof lK_ge. lia. Qed.
Lemma PZ : Z.of_nat P = (23 * l + 4)%Z.
Proof. unfold P, P0K, l. lia. Qed.
Lemma WWZ : (4 ^ Z.of_nat (S P) = W * W)%Z.
Proof. unfold W. rewrite <- N2Z.inj_mul, <- W_sq, p4_Zr. reflexivity. Qed.
Lemma CzZ : Cz P = Czz l W.
Proof.
  unfold P. rewrite (Cz_K ka Hk). fold P. pose proof (pow4_L P) as E. rewrite WWZ in E. unfold Czz. rewrite <- PZ. lia.
Qed.
Lemma dZ : Z.of_N (dK ka) = dz l W.
Proof.
  rewrite dK_Z. unfold dz, W. rewrite N2Z.inj_pow, nat_N_Z. change (Z.of_N 2) with 2%Z.
  rewrite (lK_Z ka ltac:(lia)). reflexivity.
Qed.
Lemma cZ : Z.of_N (cK ka) = cz l.
Proof. unfold cK, cz. rewrite N2Z.inj_add, N2Z.inj_mul, uZ. reflexivity. Qed.
Lemma WuZ : (3 * l + 1 <= W)%Z.
Proof. rewrite <- uZ. unfold W. pose proof u_W. lia. Qed.
Lemma GKZ i : Z.of_N (GK ka i) = Gz l W (Z.of_N (16 ^ N.of_nat i)) (Z.of_N (Ai i)).
Proof.
  assert (HE : (1 <= Z.of_N (16 ^ N.of_nat i))%Z) by (pose proof (N.pow_nonzero 16 (N.of_nat i) ltac:(lia)); lia).
  pose proof (Gz_pos l W _ (Z.of_N (Ai i)) lZ HE ltac:(lia) WuZ) as HG.
  unfold GK. unfold Gz in *. rewrite <- cZ in *. unfold W, l in *.
  rewrite N2Z.inj_sub; [rewrite !N2Z.inj_add, !N2Z.inj_mul; change (Z.of_N 2) with 2%Z; change (Z.of_N 29) with 29%Z; change (Z.of_N 61) with 61%Z; lia|].
  apply N2Z.inj_le. rewrite !N2Z.inj_add, !N2Z.inj_mul. change (Z.of_N 2) with 2%Z. change (Z.of_N 29) with 29%Z. change (Z.of_N 61) with 61%Z. lia.
Qed.
Lemma gk_GK i : forall k, gk (dK ka) (GK ka i) k = GK ka (i + k).
Proof.
  induction k as [|k IH]; [rewrite Nat.add_0_r; reflexivity|]. cbn [gk]. rewrite IH.
  apply N2Z.inj. rewrite N2Z.inj_add, N2Z.inj_mul, !GKZ, dZ. change (Z.of_N 16) with 16%Z. rewrite Gz_step.
  replace (i + S k)%nat with (S (i + k)) by lia. cbn [Ai Pat].
  replace (N.of_nat (S (i + k))) with (N.succ (N.of_nat (i + k))) by lia. rewrite N.pow_succ_r'.
  rewrite N2Z.inj_add, !N2Z.inj_mul. reflexivity.
Qed.
End Kappa.
Section Main.
Variables (od : bool) (n nn : nat).
Let ka := kaP od n.
Let i0 := i0K ka.
Lemma Hk : (3 <= ka)%nat.
Proof. unfold ka, kaP. destruct od; lia. Qed.
(* Every visit ends in n+2 copies of hexadecimal D followed by 8.
   The borrow from the higher digits is 1 or 2 according to ka's parity.
   This split also works at the first visit of an odd register. *)
Let h := (n + 3)%nat.
Let lastBlock := 16 * Pat 13 (n + 2) + 8.
Let borrow : N := if od then 1 else 2.
Let middle := 48 * uK ka + 139.
Lemma last_block :
  lastBlock + 64 * lK ka + 27 = borrow * p16 h + Ai h /\
  lastBlock < p16 h /\ exc lastBlock = (-1 - Z.of_nat n)%Z.
Proof.
  assert (Q : p16 h = 16 * p16 (n + 2)) by (unfold h; rewrite Nat.add_succ_r; apply p16_S).
  pose proof (Pat_eq 13 (n+2)) as D. pose proof (Ai_5 h) as A.
  pose proof (u_P od n) as U. rewrite <- pow16_4 in U. fold ka in U.
  pose proof (lK_4 ka ltac:(pose proof Hk; lia)) as L. fold (uK ka) in L.
  unfold lastBlock. split; [unfold borrow; destruct od; lia|]. split; [lia|].
  rewrite exc_16' by lia. rewrite (exc_Pat 13 (n+2) ltac:(lia)).
  change (exc 13) with (-1)%Z. change (exc 8) with 1%Z. lia.
Qed.
Lemma middle_excess r :
  exc (middle * p16 r + Ai r - borrow) = (if od then 3 else 1)%Z.
Proof.
  assert (B : borrow <= 2) by (unfold borrow; destruct od; lia).
  destruct r as [|r].
  - change (p16 0) with 1. change (Ai 0) with 0.
    replace (middle * 1 + 0 - borrow) with (48 * p4 ka + (139 - borrow)) by (unfold middle, uK; lia).
    rewrite exc_m1 by (exact Hk || lia). unfold borrow. destruct od; reflexivity.
  - rewrite p16_S. cbn [Ai Pat].
    replace (middle * (16*p16 r) + (16*Ai r+3) - borrow)
      with (16 * (middle * p16 r + Ai r) + (3 - borrow)) by lia.
    rewrite exc_16' by lia. rewrite exc_16 by (pose proof (Ai_5 r); lia).
    unfold middle, uK, Ai. rewrite exc_Pat, exc_m1 by (exact Hk || lia).
    unfold borrow. destruct od; reflexivity.
Qed.
Lemma lower_word k : exists Y,
  Y + 64 * lK ka + 27 = middle * p16 (i0 + k) + Ai (i0 + k) /\
  exc Y = (2 + (if od then -Z.of_nat n else -2 - Z.of_nat n))%Z.
Proof.
  set (r := (i0 + k - h)%nat).
  assert (I : (i0 + k = r + h)%nat) by (unfold r, i0, h, ka; rewrite i0_P; destruct od; lia).
  destruct last_block as (E & L & V).
  exists ((middle * p16 r + Ai r - borrow) * p16 h + lastBlock). split.
  - assert (Q : Ai (i0 + k) = Ai r * p16 h + Ai h) by (rewrite I; apply Pat_app).
    assert (B : borrow <= middle * p16 r + Ai r).
    { pose proof (p16_pos r). unfold borrow, middle. destruct od; nia. }
    rewrite Q, I, p16_add, N.mul_sub_distr_r. nia.
  - rewrite exc_16 by exact L. rewrite middle_excess, V. destruct od; lia.
Qed.
Hypothesis Hnn : (1 <= nn)%nat.
Hypothesis Hsz : (4 * (i0K ka + nn) + 2 * ka + 8 <= PbK ka)%nat.
Let P := P0K ka.
Let j := (ka + 3)%nat.
Let d := dK ka.
Let G0 := GK ka i0.
Let l := Z.of_N (lK ka).
Let W := Z.of_N (WK ka).
Let Ez (i : nat) := Z.of_N (16 ^ N.of_nat i).
Let Az (i : nat) := Z.of_N (Ai i).
Let T := Tv (wYK od (n + 2)).
Lemma Hj : j = jW od (n + 2).
Proof. unfold j, ka. symmetry. apply jW_P. Qed.
Lemma HAz i : (5 * Az i + 1 = Ez i)%Z.
Proof. unfold Az, Ez. rewrite <- (Ai_5 i). lia. Qed.
Lemma HEz1 i : (1 <= Ez i)%Z.
Proof. unfold Ez. pose proof (N.pow_nonzero 16 (N.of_nat i) ltac:(lia)). lia. Qed.
Lemma HEzS i : (Ez (S i) = 16 * Ez i)%Z.
Proof. unfold Ez. replace (N.of_nat (S i)) with (N.succ (N.of_nat i)) by lia. rewrite N.pow_succ_r'. lia. Qed.
Lemma szZ x : (x <= i0 + nn)%nat -> (256 * ((3 * l + 1) * Ez x) <= W)%Z.
Proof.
  intro Hx. pose proof (W_sz ka Hk x ltac:(unfold i0 in Hx; lia)) as H. unfold l. rewrite <- (uZ ka Hk). unfold W, Ez. lia.
Qed.
Lemma HE0 : (Ez i0 = 64 * (if od then 1 else 4) * (3 * l + 1))%Z.
Proof.
  unfold Ez, i0, ka. rewrite E0_P. fold ka. unfold l. rewrite <- (uZ ka Hk). destruct od; lia.
Qed.
Lemma GZ k : Z.of_N (gk d G0 k) = Gz l W (Ez (i0 + k)) (Az (i0 + k)).
Proof. unfold d, G0. rewrite (gk_GK ka Hk). apply (GKZ ka Hk). Qed.
Lemma G1 k : (1 <= Gz l W (Ez k) (Az k))%Z.
Proof. apply Gz_pos; [apply (lZ ka Hk) | apply HEz1 | unfold Az; lia | apply (WuZ ka Hk)]. Qed.
Lemma GC k : (k <= nn)%nat -> (Gz l W (Ez (i0 + k)) (Az (i0 + k)) <= Czz l W)%Z.
Proof. intro H. apply sz_gmax; [apply (lZ ka Hk) | apply HEz1 | apply HAz | apply szZ; lia]. Qed.
Lemma C0 : (0 <= Cz P)%Z.
Proof. unfold P. rewrite (CzZ ka Hk). pose proof (GC 0 ltac:(lia)). pose proof (G1 (i0 + 0)). fold l W. lia. Qed.
Lemma CnZ : Z.of_N (Cn P) = Czz l W.
Proof. unfold Cn. rewrite Z2N.id by exact C0. apply (CzZ ka Hk). Qed.
Lemma gC k : (k <= nn)%nat -> gk d G0 k <= Cn P.
Proof. intro H. apply N2Z.inj_le. rewrite GZ, CnZ. apply GC. exact H. Qed.
Lemma QhZ a : Qh P d G0 a = Qz l W (Ez (i0 + a)) (Az (i0 + a)).
Proof.
  unfold Qh. rewrite GZ. unfold d. rewrite (dZ ka Hk). unfold P. rewrite (CzZ ka Hk), (WWZ ka Hk). reflexivity.
Qed.
Lemma MZ : Z.of_N (p4 (S j)) = (256 * (3 * l + 1))%Z.
Proof. unfold j. rewrite M_u, N2Z.inj_mul, (uZ ka Hk). reflexivity. Qed.
Lemma MZ' : (4 ^ Z.of_nat (S j) = 256 * (3 * l + 1))%Z.
Proof. rewrite <- MZ, p4_Zr. reflexivity. Qed.
Lemma HT : (15 * Z.of_N T + 16 = (160 + 256 * (if od then 9 else 6)) * (3 * l + 1))%Z.
Proof.
  pose proof (wY_Tv od (n + 2)) as H. rewrite (u_P od n) in H. fold ka in H. fold T in H.
  unfold l. rewrite <- (uZ ka Hk). destruct od; lia.
Qed.
Lemma HTlt : (0 <= Z.of_N T < 4 ^ Z.of_nat (S j))%Z.
Proof.
  pose proof (Tv_lt (wYK od (n + 2))) as H. rewrite wY_len, <- Hj in H. fold T in H.
  rewrite <- p4_Zr. lia.
Qed.
Lemma win_ex : exists t t', (15 * (Czz l W - Gz l W (Ez i0) (Az i0) - Z.of_N T) = 4 ^ Z.of_nat (S j) * t)%Z /\
                           (15 * (Qz l W (Ez i0) (Az i0) - Z.of_N T) = 4 ^ Z.of_nat (S j) * t')%Z.
Proof.
  destruct (W_M ka Hk) as [W' HW'].
  assert (HW : (W = 256 * (3 * l + 1) * Z.of_N W')%Z).
  { unfold W. rewrite HW'. fold j. rewrite N2Z.inj_mul, MZ. reflexivity. }
  pose proof (win_div l W (Z.of_N W') (Ez i0) (Az i0) (Z.of_N T) _ _ (HAz i0) HE0 HW HT) as E1.
  pose proof (Gz_divM l W (Ez i0) (Az i0) _ (HAz i0) HE0) as E2.
  eexists. eexists. split; [rewrite MZ'; exact E1|].
  rewrite Qz_div, E1, E2, MZ'. rewrite HW at 5.
  instantiate (1 := (30 * Z.of_N W' * (W + 1) - 9 * (if od then 1 else 4) * (29 + 10 * (3 * l + 1)) * (10 * W + 1) - (if od then 9 else 6)
                     + 30 * (9 * (if od then 1 else 4) * (29 + 10 * (3 * l + 1)) * (10 * W + 1)) - 30 * (Z.of_N W' * W))%Z).
  ring.
Qed.
Lemma L_win : (Cn P - G0) mod p4 (S j) = T.
Proof.
  destruct win_ex as (t & _ & E & _).
  assert (HG : G0 <= Cn P) by (apply (gC 0); (clear - Hnn;lia)).
  apply N2Z.inj. rewrite N2Z.inj_mod. rewrite (N2Z.inj_sub _ _ HG). rewrite CnZ.
  change G0 with (gk d G0 0). rewrite GZ, Nat.add_0_r, p4_Zr.
  exact (mod15 (Z.of_nat (S j)) _ _ t (Nat2Z.is_nonneg _) E HTlt).
Qed.
Lemma Q0pos : (0 <= Qh P d G0 0)%Z.
Proof. rewrite QhZ. apply Qz_pos; [apply (lZ ka Hk) | unfold W; lia | pose proof (G1 (i0 + 0)); lia]. Qed.
Lemma L_q : Z.to_N (Qh P d G0 0) mod p4 (S j) = T.
Proof.
  destruct win_ex as (_ & t' & _ & E).
  apply N2Z.inj. rewrite N2Z.inj_mod. rewrite (Z2N.id _ Q0pos). rewrite QhZ, Nat.add_0_r, p4_Zr.
  exact (mod15 (Z.of_nat (S j)) _ _ t' (Nat2Z.is_nonneg _) E HTlt).
Qed.
Lemma Pfacts : N.of_nat P = 23 * lK ka + 4 /\ 4 * N.of_nat ka <= lK ka + 3 /\ 21 <= lK ka /\ p4 j = 64 * uK ka /\ 3 * lK ka + 1 = uK ka.
Proof.
  split; [unfold P, P0K; lia|]. split; [apply (lK_lin ka Hk)|]. split; [apply (lK_ge ka Hk)|].
  split; [unfold j, uK; replace (ka + 3)%nat with (3 + ka)%nat by lia; rewrite p4_add; reflexivity|].
  apply lK_4. pose proof Hk. lia.
Qed.
Lemma hdiv : (15 * G0 + d) mod p4 (S j) = 0.
Proof.
  pose proof (Gz_divM l W (Ez i0) (Az i0) _ (HAz i0) HE0) as E2.
  apply N2Z.inj. rewrite N2Z.inj_mod, MZ, N2Z.inj_add, N2Z.inj_mul. change (Z.of_N 15) with 15%Z. change (Z.of_N 0) with 0%Z.
  change G0 with (gk d G0 0). rewrite GZ, Nat.add_0_r. unfold d. rewrite (dZ ka Hk). fold l W. rewrite E2.
  rewrite Z.mul_comm. apply Z.mod_mul. pose proof (lZ ka Hk) as Hl. fold l in Hl. lia.
Qed.
Theorem bounds_K : resBounds P j j d G0 nn (nn - 1).
Proof.
  destruct Pfacts as (EP & Hlin & Hl21 & Ej & Eu).
  unfold resBounds, passRange. repeat split.
  - lia.
  - exact C0.
  - apply N2Z.inj_le. change G0 with (gk d G0 0). rewrite GZ. pose proof (G1 (i0 + 0)). lia.
  - exact hdiv.
  - apply gC. lia.
  - assert (H : Cn P < 2 * p4 (S P)).
    { apply N2Z.inj_lt. rewrite CnZ, N2Z.inj_mul, p4_Zr. unfold P. rewrite (WWZ ka Hk). fold l W. unfold Czz.
      pose proof (lZ ka Hk) as Hl. fold l in Hl. change (Z.of_N 2) with 2%Z. lia. }
    lia.
  - rewrite L_win. unfold T. rewrite Hj. apply pass_wY; [lia | rewrite <- Hj; unfold j; lia | rewrite <- Hj, Ej; lia].
  - lia.
  - exact Q0pos.
  - rewrite QhZ. unfold P. rewrite (WWZ ka Hk). fold l W.
    apply sz_q; [apply (lZ ka Hk) | apply HEz1 | apply HAz|].
    rewrite <- HEzS. apply szZ. lia.
  - rewrite L_q. unfold T. rewrite Hj. apply win_wY; try lia; rewrite <- ?Hj; try rewrite Ej; unfold j; (clear - EP Eu Hl21 Hlin P j ka;lia).
Qed.
Lemma register_K k : (k <= nn)%nat -> Reg P d G0 (kcK ka) k.
Proof.
  intro K. pose proof (res_value P j d G0 nn (proj1 bounds_K) k K) as EV.
  rewrite GZ in EV. unfold P in EV. rewrite (V0_K ka Hk), (PZ ka Hk) in EV. fold P l in EV.
  destruct (lower_word k) as (Y & E & X). set (i := (i0+k)%nat) in *.
  assert (EY : (Z.of_N Y + 64*l + 27 = (48*(3*l+1)+139)*Ez i + Az i)%Z).
  { apply (f_equal Z.of_N) in E. unfold middle in E.
    rewrite !N2Z.inj_add, !N2Z.inj_mul, N2Z.inj_add, N2Z.inj_mul, (uZ ka Hk) in E. unfold Ez, Az, l. lia. }
  assert (C : 1 <= cK ka * p16 i) by (pose proof (p16_pos i); unfold cK; nia).
  assert (B : Y < p4 (S (wK ka))).
  { rewrite (W_w ka Hk). pose proof (szZ i ltac:(unfold i; lia)).
    pose proof (HAz i). pose proof (HEz1 i). pose proof (lZ ka Hk). unfold W in *. lia. }
  assert (EN : Tv (Bk P d G0 k) = p4 (S (wK ka)) * (cK ka * p16 i - 1) + Y).
  { apply N2Z.inj. rewrite EV, (W_w ka Hk), N2Z.inj_add, !N2Z.inj_mul,
      (N2Z.inj_sub _ _ C), N2Z.inj_mul, (cZ ka Hk).
    fold W l (Ez i). pose proof (V_form l W _ _ (HAz i)). lia. }
  unfold Reg. rewrite word_excess by apply NF_fR.
  assert (L : length (Bk P d G0 k) = S P) by (unfold Bk, wk; now rewrite chB_length, lowW_length).
  rewrite L, EN, N.mul_comm, exc_add by exact B.
  replace (cK ka*p16 i-1) with ((cK ka-1)*p16 i+(p16 i-1))
    by (clear - i ka; rewrite N.mul_sub_distr_r; pose proof (p16_pos i); unfold cK; lia).
  rewrite exc_16 by (pose proof (p16_pos i); lia). rewrite pow16_4, exc_3s, X.
  replace (cK ka-1) with (120*p4 ka+347) by (unfold cK,uK; lia).
  rewrite (exc_c1 ka Hk). unfold ka at 1. rewrite kc_P. fold ka P. lia.
Qed.
Theorem reservoir_P : reservoir P j j d G0 nn (nn - 1) (kcK ka).
Proof. split; [exact bounds_K|]. intros k Hk. apply register_K. lia. Qed.
End Main.
Theorem reservoir_K ka nn : (3 <= ka)%nat -> (1 <= nn)%nat -> (4 * (i0K ka + nn) + 2 * ka + 8 <= PbK ka)%nat ->
  reservoir (P0K ka) (ka + 3) (ka + 3) (dK ka) (GK ka (i0K ka)) nn (nn - 1) (kcK ka).
Proof.
  intros Hk Hnn Hsz. destruct (ka_cases ka Hk) as (od & n & ->). exact (reservoir_P od n nn Hnn Hsz).
Qed.
End lin3e36_res.

Module lin3e36_resK.
Import lin3r_rules lin3t_round lin3k_phi lin3e16_res lin3e19_cert lin3e21_res lin3e21_chk lin3e26_step lin3e30_gen lin3e35_kap lin3e35_hcr lin3e36_deb
 lin3e36_res.
Definition G0K (ka : nat) : N := GK ka (i0K ka).
Definition fitsK (ka nn : nat) : Prop := (1 <= nn)%nat /\ (4 * (i0K ka + nn) + 2 * ka + 8 <= PbK ka)%nat.
Section Kappa.
Variables (ka nn : nat).
Hypothesis Hk : (3 <= ka)%nat.
Hypothesis Hfit : fitsK ka nn.
Let P0 := P0K ka.
Let d := dK ka.
Let G0 := G0K ka.
Let kc := kcK ka.
Let j := (ka + 3)%nat.
Lemma reservoir_ok : reservoir P0 j j d G0 nn (nn - 1) kc.
Proof. destruct Hfit as [H1 H2]. exact (reservoir_K ka nn Hk H1 H2). Qed.
Theorem ResOK_K cnt a : (4 <= a)%nat -> (a + 2 * cnt <= nn + 1)%nat ->
  ResOK P0 (c1Z P0 d kc) (kpZ P0 kc) kc j j (Z.of_nat (rk P0 d G0 (a - 4))) (Z.of_nat (rk P0 d G0 (a - 2))) (chks P0 d G0 a cnt).
Proof.
  intros Ha Hm. destruct Hfit as [H1 _]. exact (ResOK_res P0 j j d G0 nn (nn - 1) kc reservoir_ok cnt a Ha ltac:(lia)).
Qed.
End Kappa.
End lin3e36_resK.

Module lin3e78_old.
Import lin3r_rules lin3t_round lin3k_phi lin3b1_jump lin3e16_child lin3e21_chk lin3r13_psi lin3s7_blk lin3e23_seq lin3e19_land lin3e35_kap lin3e36_deb
 lin3e35_hcr lin3e36_ar lin3e36_res lin3e36_resK lin3e16_res lin3e21_res lin3e21_pass lin3e19_can.
Local Open Scope Z_scope. Local Open Scope N_scope.
Lemma p4_lin a : (3 <= a)%nat -> 8 * N.of_nat a + 3 <= p4 a.
Proof.
  induction 1 as [|a Ha IH]; [cbn; lia|]. rewrite pow4_S. lia.
Qed.
Definition sO (ka i : nat) : N := 40 * lK ka + 84 + cK ka * Ai i.
(* B is the only digit with dlt > 3.  Except in the last place it
   costs at least 16 units of distance from the next power of four. *)
Lemma sD_gap w :
  16*sD w + Tv w <= 48*N.of_nat (length w) + p4 (S (length w)) + 8.
Proof.
  induction w as [|x w IH]; [cbn; lia|].
  destruct w as [|y w]; [destruct x; cbn; lia|].
  cbn [sD Tv length] in *. rewrite (pow4_S (S (S (length w)))).
  assert (16 <= p4 (S (S (length w)))) by (change 16 with (p4 2); apply N.pow_le_mono_r; lia).
  destruct x; cbn [dlt tdg]; lia.
Qed.
(* If the A heading a suffix of length j fails its guard, then
   3*valW = Tv+sD gives a gap d <= sD+4 on its tail. *)
Definition clearWord X l := forall j d, (1 <= j <= l)%nat ->
  0 < d /\ 15*d <= 48 * N.of_nat j + 24 -> (X + d) mod p4 (S j) <> 0.
Lemma clear_ok w : NF w -> clearWord (Tv w) (length w) -> okW w.
Proof.
  induction 1 as [|x w Hx Hw IH]; [intros; exact I|].
  cbn [length Tv okW]. intro C. split.
  - apply IH. intros j d J D H. apply (C j d ltac:(lia) D).
    destruct (p4_div (S j) (S (length w)) ltac:(lia)) as [a A].
    rewrite A. replace (tdg x * (a * p4 (S j)) + Tv w + d)
      with (Tv w + d + (tdg x * a) * p4 (S j)) by ring.
    rewrite N.Div0.mod_add. exact H.
  - destruct x; try exact I; cbn in Hx; try discriminate.
    pose proof (T_rel w). pose proof (Tv_bnd w).
    pose proof (sD_gap w). pose proof (lin3e0_fastphi.LpN_q (length w)).
    destruct (N.le_gt_cases (valW w + 2) (LpN (length w))) as [L|L]; [exact L|].
    exfalso. set (j := S (length w)) in *.
    apply (C j (p4 j - Tv w) ltac:(unfold j; lia) ltac:(unfold j in *; lia)).
    change (tdg pA) with 3. replace (3 * p4 j + Tv w + (p4 j - Tv w)) with (1 * p4 (S j))
      by (rewrite pow4_S; lia). apply N.Div0.mod_mul.
Qed.

Lemma mod_low x m n : (m <= n)%nat -> x mod p4 n mod p4 m = x mod p4 m.
Proof.
  intro H. destruct (p4_div m n H) as [a A].
  rewrite A, N.mul_comm, N.Div0.mod_mul_r, N.mul_comm, N.Div0.mod_add.
  apply N.Div0.mod_mod.
Qed.
(* A suffix which has enough room for the full word settles all
   larger widths. The higher digits can be arbitrary. *)
Lemma clear_prefix V X l n : V mod p4 (S l) = X -> 15*X + 48*N.of_nat n + 24 < 15*p4 (S l) ->
  clearWord X l -> clearWord V n.
Proof.
  intros E B C j d J D H.
  destruct (le_lt_dec j l) as [L|L].
  - apply (C j d ltac:(lia) D). rewrite <- E.
    rewrite <- (mod_low _ (S j) (S l)) by lia. rewrite N.Div0.add_mod_idemp_l.
    rewrite mod_low by lia. exact H.
  - assert (Q : (V+d) mod p4 (S l) = 0).
    { rewrite <- (mod_low _ (S l) (S j)) by lia. rewrite H. apply N.Div0.mod_0_l. }
    assert (U : X+d < p4 (S l)) by (clear - B J D; lia).
    rewrite <- N.Div0.add_mod_idemp_l, E, (N.mod_small _ _ U) in Q. clear - Q D. lia.
Qed.
Lemma p4_limit m : (6 <= m)%nat -> 360 * N.of_nat m + 900 <= p4 m.
Proof. induction 1 as [|m M IH]; [cbn; lia|]. rewrite pow4_S. lia. Qed.

(* At width m all terms containing 4^ka vanish. For the smallest
   widths m = j+1. Otherwise j <= 2*m+2. The counter test starts at
   index one. Its initial register has a separate final digit. *)
Inductive readKind := Low | Return | Counter.
Definition guardCutoff b := match b with Low => 4%nat | _ => 5%nat end.
Definition guardLimit b m := if Nat.ltb m (guardCutoff b) then (4*m-2)%nat else (8*m+10)%nat.
Definition guardGap b i m d : Prop :=
  match b with
  | Low => 15*d mod p4 m <> (16 + 1044*p16 i) mod p4 m
  | Return => (15*d + 2088*p16 i) mod p4 m <> 88 mod p4 m
  | Counter => (15*d + 348*p16 i) mod p4 m <> 8 mod p4 m
  end.
(* At most five base-four digits are needed for the small widths.
   It suffices that 16^i is 1, 16 or a multiple of 256. *)
Lemma small_gap i m b d : (b = Counter -> (1 <= i)%nat) ->
  (2 <= m < 10)%nat -> 0 < d <= N.of_nat (guardLimit b m) -> guardGap b i m d.
Proof.
  intros Hi M D. set (r := Nat.min m 5).
  assert (R : (r <= m)%nat) by (unfold r; lia).
  assert (Q : (r = 2%nat /\ d <= 6) \/ (r = 3%nat /\ d <= 10) \/
    (r = 4%nat /\ d <= (match b with Low => 42 | _ => 14 end)) \/ (r = 5%nat /\ d <= 82)).
  { unfold r, guardLimit, guardCutoff in *. destruct b; destruct (Nat.ltb _ _) eqn:T in D;
      apply Nat.ltb_lt in T || apply Nat.ltb_ge in T; lia. }
  assert (E : (p16 i = 1 /\ b <> Counter) \/ p16 i = 16 \/ exists a, p16 i = 256*a).
  { destruct i as [|[|i]]; [left; split; [reflexivity|intro H; specialize (Hi H); lia]|right; left; reflexivity|].
    right; right. exists (p16 i). rewrite !p16_S. lia. }
  assert (C : forall x y, x mod p4 m = y mod p4 m -> exists a c, x + a*p4 r = y + c*p4 r).
  { intros x y H. apply (f_equal (fun x => x mod p4 r)) in H. cbv beta in H.
    rewrite !mod_low in H by lia. exists (y / p4 r), (x / p4 r).
    pose proof (lin3e19_can.p4_pos r).
    rewrite (N.div_mod x (p4 r) ltac:(lia)) at 1. rewrite (N.div_mod y (p4 r) ltac:(lia)) at 2.
    rewrite H. ring. }
  destruct D as [P _]. unfold guardGap.
  destruct b; intro H; apply C in H as (a & c & H);
    destruct Q as [[Q D]|[[Q D]|[[Q D]|[Q D]]]]; rewrite Q in H;
    destruct E as [[X N]|[X|[u X]]]; try exact (N eq_refl); rewrite X in H; clear - P D H; lia.
Qed.
(* For m large, either all terms fit below 4^m, or reduction
   modulo 4^min(m,2i) leaves just the constant. *)
Lemma guard_gap b i m d : (b = Counter -> (1 <= i)%nat) ->
  (2 <= m)%nat -> 0 < d <= N.of_nat (guardLimit b m) -> guardGap b i m d.
Proof.
  intros Hi M D. destruct (lt_dec m 10) as [L|L]; [apply small_gap; [exact Hi|lia|lia]|].
  assert (B : d <= 8*N.of_nat m+10) by (unfold guardLimit in D; destruct (Nat.ltb m (guardCutoff b)); lia).
  unfold guardGap. destruct (le_lt_dec (2*i+6) m) as [I|I].
  - assert (A : 4096 * p16 i <= p4 m).
    { rewrite pow16_4. change 4096 with (p4 6). rewrite <- p4_add. apply N.pow_le_mono_r; lia. }
    pose proof (p4_limit m ltac:(lia)). destruct b; rewrite !N.mod_small by lia; lia.
  - set (r := Nat.min m (2*i)).
    assert (R : (6 <= r <= m /\ r <= 2*i /\ m <= r+5)%nat) by (unfold r; lia).
    pose proof (p4_limit r ltac:(lia)).
    assert (E : forall x y, (x + y * p16 i) mod p4 m mod p4 r = x mod p4 r).
    { intros x y. rewrite mod_low by lia. rewrite pow16_4.
      destruct (p4_div r (2*i) ltac:(lia)) as [a A]. rewrite A, N.mul_assoc. apply N.Div0.mod_add. }
    destruct b; intro X;
      apply (f_equal (fun x => x mod p4 r)) in X; cbv beta in X;
      rewrite E, mod_low in X by lia; rewrite !N.mod_small in X by lia; lia.
Qed.

Lemma mod_balance x y q a b : x + a*q = y + b*q -> x mod q = y mod q.
Proof. intro E. rewrite <- (N.Div0.mod_add x a q), E. apply N.Div0.mod_add. Qed.
Lemma sO_15 ka i : (1 <= ka)%nat -> 15 * sO ka i + 160 * uK ka = 1044 * 16 ^ N.of_nat i + 360 * (uK ka * 16 ^ N.of_nat i) + 16.
Proof.
  intro Hk. unfold sO, cK, uK. rewrite <- (lK_4 ka Hk), <- (Ai_5 i). ring.
Qed.
Lemma clear_register (b:bool) ka i X l : (3 <= ka)%nat -> (l <= 2*ka+4)%nat ->
  (if b then X + 8 = 2 * sO ka i else X + sO ka i = p4 (S l)) -> clearWord X l.
Proof.
  intros K L T j d J D H.
  set (m := Nat.min (S j) (if b then S (S ka) else S ka)).
  assert (M : (2 <= m <= S j)%nat) by (unfold m; destruct b; lia).
  set (kind := if b then Return else Low).
  assert (B : d <= N.of_nat (guardLimit kind m)).
  { unfold kind, guardLimit. destruct (Nat.ltb m _) eqn:E.
    - apply Nat.ltb_lt in E. unfold m, guardCutoff in *. destruct b; lia.
    - unfold m. destruct b; lia. }
  pose proof (guard_gap kind i m d ltac:(unfold kind; destruct b; discriminate) ltac:(lia) ltac:(lia)) as R.
  assert (Q : (X + d) mod p4 m = 0) by (rewrite <- (mod_low _ m (S j)) by lia; rewrite H; apply N.Div0.mod_0_l).
  apply N.Lcm0.mod_divide in Q as [z Z].
  pose proof (sO_15 ka i ltac:(lia)) as U.
  unfold kind in R. destruct b; cbn [guardGap] in R; apply R.
  - destruct (p4_div m (S (S ka)) ltac:(clear - m; unfold m; lia)) as [f F].
    rewrite !pow4_S in F. fold (uK ka) in F.
    apply (mod_balance _ _ _ (45*f*p16 i) (15*z+20*f)).
    replace (45*f*p16 i*p4 m) with (45*p16 i*(f*p4 m)) by ring. rewrite <- F. clear - F T U Z. lia.
  - destruct (p4_div m (S ka) ltac:(clear - m; unfold m; lia)) as [f F].
    rewrite pow4_S in F. fold (uK ka) in F.
    destruct (p4_div m (S l) ltac:(clear - M J; lia)) as [a A].
    apply (mod_balance _ _ _ (15*a+40*f) (15*z+90*f*p16 i)).
    rewrite (N.mul_add_distr_r (15*z)). replace (90*f*p16 i*p4 m) with (90*p16 i*(f*p4 m)) by ring.
    rewrite <- F. clear - F T U Z A. lia.
Qed.
Lemma sO_size ka i : (3 <= ka)%nat -> (i < i0K ka)%nat ->
  8 <= 2 * sO ka i /\ 2 * sO ka i + 4 * N.of_nat (PbK ka) + 2 < p4 (S (2*ka+4)).
Proof.
  intros K I. split; [unfold sO; lia|].
  assert (A : 64 <= uK ka) by (change 64 with (p4 3); unfold uK; apply N.pow_le_mono_r; lia).
  assert (B : p16 i <= 16 * uK ka).
  { unfold i0K in I. pose proof (Nat.Div0.mul_div_le ka 2). rewrite pow16_4. unfold uK.
    change 16 with (p4 2). rewrite <- p4_add. apply N.pow_le_mono_r; lia. }
  replace (S (2*ka+4)) with (5 + (ka+ka))%nat by lia.
  rewrite !p4_add. change (p4 5) with 1024. fold (uK ka).
  pose proof (sO_15 ka i ltac:(lia)). pose proof (Pb_val ka K).
  pose proof (lK_4 ka ltac:(lia)) as F. fold (uK ka) in F.
  pose proof (N.mul_le_mono_l _ _ (uK ka) B).
  pose proof (N.mul_le_mono_r _ _ (uK ka) A). lia.
Qed.
Section Old.
Variables (ka i : nat).
Hypothesis Hk : (3 <= ka)%nat.
Let P := P0K ka.
Let d := dK ka.
Let l := Z.of_N (lK ka).
Let W := Z.of_N (WK ka).
Let E := Z.of_N (16 ^ N.of_nat i).
Let A := Z.of_N (Ai i).
Let Y := Cn P - GK ka i.
Let m := wK ka.
Let s := sO ka i.
Let s4 := (10 * lK ka + 21 + (87 + 30 * uK ka) * Ai i)%N.
Lemma o_s4 : s = 4 * s4.
Proof. unfold s, sO, s4, cK. lia. Qed.
Section Range.
Hypothesis Hi : (i <= S (i0K ka))%nat.
Lemma o_AE : (5 * A + 1 = E)%Z.
Proof. unfold A, E. rewrite <- (Ai_5 i). lia. Qed.
Lemma o_E1 : (1 <= E)%Z.
Proof. unfold E. pose proof (N.pow_nonzero 16 (N.of_nat i) ltac:(lia)). lia. Qed.
Lemma o_sz : (256 * ((3 * l + 1) * E) <= W)%Z.
Proof.
  pose proof (Pb_val ka Hk) as EP. pose proof (lK_lin ka Hk) as L.
  assert (H : (4 * i + 2 * ka + 8 <= PbK ka)%nat).
  { unfold i0K in Hi. pose proof (Nat.Div0.mul_div_le ka 2). lia. }
  pose proof (W_sz ka Hk i H) as X. unfold l, W, E. rewrite <- (uZ ka Hk). lia.
Qed.
Lemma o_sZ : Z.of_N s = (40 * l + 84 + cz l * A)%Z.
Proof. unfold s, sO. rewrite !N2Z.inj_add, !N2Z.inj_mul, (cZ ka Hk). reflexivity. Qed.
Lemma o_lW : (21 <= l)%Z /\ (3 * l + 1 <= W)%Z.
Proof. split; [apply (lZ ka Hk) | apply (WuZ ka Hk)]. Qed.
Lemma o_C0 : (0 <= Cz P)%Z.
Proof.
  destruct o_lW as [Hl HW]. unfold P. rewrite (CzZ ka Hk). fold l W. unfold Czz.
  assert (H : (W * 64 <= W * W)%Z) by (apply Z.mul_le_mono_nonneg_l; lia). lia.
Qed.
Lemma o_le : GK ka i <= Cn P.
Proof.
  apply N2Z.inj_le. rewrite (GKZ ka Hk). fold l W E A.
  destruct o_lW as [Hl HW]. pose proof o_C0 as HC.
  unfold Cn. rewrite Z2N.id by exact HC. unfold P. rewrite (CzZ ka Hk). fold l W.
  apply sz_gmax; [exact Hl | apply o_E1 | apply o_AE | apply o_sz].
Qed.
Lemma o_YZ : Z.of_N Y = (2 * (W * W) + 2 * W - 2 * cz l * W * E - Z.of_N s)%Z.
Proof.
  unfold Y. rewrite (N2Z.inj_sub _ _ o_le), (GKZ ka Hk). fold l W E A.
  unfold Cn. rewrite Z2N.id by exact o_C0. unfold P. rewrite (CzZ ka Hk). fold l W. rewrite o_sZ. unfold Czz, Gz. ring.
Qed.
Lemma o_Wm : WK ka = p4 m.
Proof. pose proof (W_w ka Hk) as H. fold m in H. rewrite pow4_S in H. lia. Qed.
Lemma o_m1 : (1 <= m)%nat.
Proof. unfold m, wK. lia. Qed.
Let W4 := Z.of_N (p4 (m - 1)).
Let cq := (87 + 30 * (3 * l + 1))%Z.
Lemma o_W4 : (W = 4 * W4)%Z /\ (1 <= W4)%Z.
Proof.
  pose proof o_m1. unfold W, W4. rewrite o_Wm. replace m with (S (m - 1)) at 1 by lia. rewrite pow4_S.
  pose proof (lin3e19_can.p4_pos (m - 1)). lia.
Qed.
Lemma o_czE : (2 * (cz l * E) <= W)%Z /\ (1 <= cz l * E)%Z.
Proof.
  destruct o_lW as [Hl HW]. pose proof o_sz as S1.
  assert (H64 : (64 * E <= (3 * l + 1) * E)%Z) by (apply Z.mul_le_mono_nonneg_r; lia).
  unfold cz. replace ((348 + 120 * (3 * l + 1)) * E)%Z with (348 * E + 120 * ((3 * l + 1) * E))%Z by ring.
  lia.
Qed.
(* The first window of Y has a fixed leading C.  The rest is
   the complement of s.  Keep an exact quotient for the return pass. *)
Lemma o_dec : exists t, Y + s = (4*t+2) * p4 m.
Proof.
  destruct o_W4 as [EW HW4]. destruct o_czE as [HC1 HC2].
  set (t := (2 * W4 - 2 * (cq * E))%Z).
  assert (T : (0 <= t)%Z).
  { assert (Ec : (cz l * E = 4 * (cq * E))%Z) by (unfold cz, cq; ring). unfold t. lia. }
  exists (Z.to_N t). rewrite <- o_Wm. apply N2Z.inj.
  rewrite N2Z.inj_add, N2Z.inj_mul, N2Z.inj_add, N2Z.inj_mul, Z2N.id by exact T.
  fold W. rewrite o_YZ. unfold t, cz, cq. change (Z.of_N 4) with 4%Z. change (Z.of_N 2) with 2%Z.
  rewrite EW. ring.
Qed.
Lemma o_mod4 : Y mod 4 = 0.
Proof.
  destruct o_dec as (t & EY). rewrite o_s4 in EY.
  replace m with (S (m-1)) in EY by (pose proof o_m1; lia).
  rewrite pow4_S in EY.
  replace Y with (((4*t+2) * p4 (m-1) - s4)*4) by lia. apply N.Div0.mod_mul.
Qed.
Lemma o_lt : Y < 2 * p4 (S P).
Proof.
  apply N2Z.inj_lt. rewrite N2Z.inj_mul, lin3e21_reg.p4_Zr. unfold P. rewrite (WWZ ka Hk). fold W. change (Z.of_N 2) with 2%Z.
  rewrite o_YZ. destruct o_czE as [HC1 HC2]. destruct o_lW as [Hl HW].
  replace (2 * cz l * W * E)%Z with (2 * (W * (cz l * E)))%Z by ring.
  assert (H : (W * 1 <= W * (cz l * E))%Z) by (apply Z.mul_le_mono_nonneg_l; lia).
  assert (Hs : 1 <= s) by (rewrite o_s4; unfold s4; lia). lia.
Qed.
End Range.
Hypothesis Hi0 : (i < i0K ka)%nat.
Let within : (i <= S (i0K ka))%nat.
Proof. lia. Qed.
Let Nw := (2*ka+4)%nat.
Lemma o_room : (S Nw <= m)%nat /\ 48*N.of_nat m + 24 < 15*s.
Proof.
  clear within Hi0.
  assert (A0 : lK ka = 4*LpN (ka-2)+1) by (unfold lK; replace (ka-1)%nat with (S (ka-2)) by lia; apply LpN_S).
  pose proof (LpN_lin (ka-2)). unfold Nw, s, sO, m, wK. lia.
Qed.
Lemma o_ok : okW (lowW Y P).
Proof.
  destruct o_room as [M R]. destruct (sO_size ka i Hk Hi0) as [_ B]. fold s Nw in B.
  assert (Sm : s < p4 m) by (apply (N.lt_le_trans _ (p4 (S Nw))); [lia|apply N.pow_le_mono_r; lia]).
  destruct (o_dec within) as (z & Ez).
  assert (T : Tv (lowW Y m) = 2 * p4 m - s).
  { pose proof (lin3r20_jumpc.Tv_lowW Y m) as T.
    rewrite (o_mod4 within), N.add_0_r in T. rewrite T.
    symmetry. apply (N.mod_unique Y _ z); rewrite pow4_S; lia. }
  assert (PS : (S P = 2*m)%nat) by exact (Pb_w ka Hk).
  apply (okW_win Y P m ltac:(lia)).
  - apply clear_ok; [apply lin3r20_jumpc.NF_lowW|]. rewrite T, lowW_length.
    set (X := p4 (S Nw)-s).
    assert (Ex : X+s=p4 (S Nw)) by (unfold X; lia).
    apply (clear_prefix _ X Nw); [|lia|exact (clear_register false ka i X Nw Hk (le_n _) Ex)].
    destruct (p4_div _ _ M) as [a Ha].
    transitivity (X mod p4 (S Nw)); [|apply N.mod_small; lia].
    apply (mod_balance _ _ _ 1 (2*a)). lia.
  - assert (U : (3 <= m)%nat) by (unfold Nw in M; lia).
    pose proof (p4_lin m U) as G. rewrite pow4_S. clear - PS T G. lia.
Qed.
Theorem old_pass : PassOK P (N.to_nat (GK ka i)) (nk P d (GK ka 0) i) (Wk P d (GK ka 0) i).
Proof.
  assert (HP : (1 <= P)%nat) by (unfold P, P0K; lia).
  assert (Hg : 1 <= GK ka i).
  { apply N2Z.inj_le. rewrite (GKZ ka Hk). destruct o_lW as [Hl HW]. apply Gz_pos; [exact Hl | exact (o_E1 within) | lia | exact HW]. }
  assert (EY : (Z.of_N Y = psi (FO P tE) (s0N P) - Z.of_N (GK ka i) + (4 * Z.of_nat P + 9))%Z).
  { unfold Y. rewrite (N2Z.inj_sub _ _ (o_le within)). unfold Cn. rewrite Z2N.id by exact (o_C0 within). unfold Cz. rewrite psiO_cells. lia. }
  destruct (pass_num P (GK ka i) Y HP Hg EY (o_mod4 within) (o_lt within) o_ok) as (_ & _ & H).
  unfold nk, Wk, wk, hk, Yk. unfold d. rewrite (gk_GK ka Hk 0 i). cbn [Nat.add]. exact H.
Qed.
End Old.
Definition chk (ka i : nat) : nat * list ps := (nk (P0K ka) (dK ka) (GK ka 0) i, Wk (P0K ka) (dK ka) (GK ka 0) i).
End lin3e78_old.

Module lin3e89_cert.
Import lin3t_round lin3k_phi lin3b1_jump lin3m3_child lin3r13_psi lin3s7_blk lin3e16_child lin3e19_land lin3e19_cert.
Local Open Scope N_scope.
Theorem e19_certS P0 c1 kp kc k0 j Wa rhoa na Wb rhob nb : (2 <= P0)%nat -> debB P0 = true ->
  lin3e16_turn.Chunk P0 kp kc Wa rhoa na -> lin3e16_turn.Chunk P0 kp kc Wb rhob nb ->
  (Z.of_nat rhob = 16 * Z.of_nat rhoa + c1)%Z ->
  (0 <= lin3e19_cycle.qY P0 c1 kp kc rhoa)%Z -> (lin3e19_cycle.qY P0 c1 kp kc rhoa <= 5 * 4 ^ Z.of_nat (S P0))%Z ->
  winB (S P0) k0 j (Z.to_N (lin3e19_cycle.qY P0 c1 kp kc rhoa / 2) mod 4 ^ N.of_nat (S j)) = true ->
  exists ct sf inc, lin3m3_child.childChk P0 (N.of_nat rhob) (N.of_nat (3 * rhoa + na + 2)) ct = Some ((2 * P0 + 3)%nat, sf, 4%nat, inc, debc P0) /\
                    (sf <= 2 * LpN (2 * P0 + 3))%N /\
                    exists hf u, NF u /\ OSt (2 * P0 + 3) hf (u ++ [pC; pA; pC; pA; pDp]) sf.
Proof.
  intros HP0 Hdeb Ha Hb Erb Hq0 Hq5 HWn.
  assert (EY : (2 * (psi (FE (S P0) tE) (N.of_nat rhob) - Z.of_N (N.of_nat (3 * rhoa + na + 2)) + (4 * Z.of_nat (S P0) + 8)) =
                lin3e19_cycle.qY P0 c1 kp kc rhoa)%Z).
  { destruct Ha as (_ & _ & Ena & _). destruct Hb as (_ & _ & _ & Ekc).
    rewrite psiE_cells, Ekc, !nat_N_Z. unfold lin3e19_cycle.qY. lia. }
  destruct Hb as (_ & Hrb & _ & _).
  destruct (debB_spec P0 Hdeb) as (Yd & Ed & EYd).
  set (Yz := (psi (FE (S P0) tE) (N.of_nat rhob) - Z.of_N (N.of_nat (3 * rhoa + na + 2)) + (4 * Z.of_nat (S P0) + 8))%Z) in *.
  assert (Eq2 : (lin3e19_cycle.qY P0 c1 kp kc rhoa / 2 = Yz)%Z) by (rewrite <- EY, Z.mul_comm; apply Z.div_mul; lia).
  rewrite Eq2 in HWn.
  assert (HY0 : (0 <= Yz)%Z) by lia.
  apply (cert_numS P0 (N.of_nat rhob) (N.of_nat (3 * rhoa + na + 2)) (debc P0) Yd (Z.to_N Yz) k0 j HP0); try assumption.
  - rewrite LpN_eq. clear - Hrb. lia.
  - clear. lia.
  - rewrite Z2N.id by exact HY0. reflexivity.
  - apply N2Z.inj_le. rewrite !N2Z.inj_mul, Z2N.id, N2Z.inj_pow, nat_N_Z by exact HY0. change (Z.of_N 2) with 2%Z.
    change (Z.of_N 5) with 5%Z. change (Z.of_N 4) with 4%Z. clear - EY Hq5. lia.
Qed.
End lin3e89_cert.

Module lin3e89_dig.
Import lin3b1_jump lin3s7_blk lin3e19_can lin3e21_reg lin3e35_kap lin3e36_res.
Local Open Scope N_scope.
Lemma p4_SS k : p4 (S (S k)) = 16 * p4 k.
Proof. rewrite !Nat2N.inj_succ, !N.pow_succ_r'. lia. Qed.
Lemma div2_spec a : (2 * (a / 2) <= a < 2 * (a / 2) + 2)%nat.
Proof. pose proof (Nat.div_mod_eq a 2). pose proof (Nat.mod_upper_bound a 2). lia. Qed.
(* Store exc Y + m. Padding on the left by j copies of a digit
   of excess −1 increases the width by j and leaves this sum fixed. *)
Definition pattern_excess d C m s := exists Y, Y+C=Pat d m /\ exc Y=(s-Z.of_nat m)%Z.
Lemma extend_pattern d C r s m : d<16 -> exc d=(-1)%Z -> (r<=m)%nat ->
  pattern_excess d C r s -> pattern_excess d C m s.
Proof.
  intros D E L (Y & Q & X). pose proof (Pat_lt d r D).
  pose proof (Pat_app d (m-r) r) as A. rewrite Nat.sub_add in A by exact L.
  exists (Pat d (m-r)*p16 r+Y). split;[lia|].
  rewrite exc_16 by lia. rewrite (exc_Pat d _ D), E, X. lia.
Qed.
(* Appending a digit on the right can also change the amount C
   subtracted from the repeated pattern. *)
Lemma append_digit d C m s C' y s' :
  C'+y=16*C+d -> y<16 -> (s'=s+1+exc y)%Z ->
  pattern_excess d C m s -> pattern_excess d C' (S m) s'.
Proof.
  intros Q L E (Y & B & X). exists (16*Y+y). split;[cbn [Pat];lia|].
  rewrite exc_16' by exact L. rewrite X. lia.
Qed.
Lemma high13 A e f :
  pattern_excess 13 (A*p4 0) 4 e -> pattern_excess 13 (A*p4 1) 5 f ->
  forall k m, ((k+9)/2<=m)%nat ->
  pattern_excess 13 (A*p4 k) m (if Nat.even k then e else f).
Proof.
  intros E F. fix IH 1. intros [|[|k]] m H.
  - exact (extend_pattern 13 _ 4 _ _ ltac:(lia) eq_refl H E).
  - exact (extend_pattern 13 _ 5 _ _ ltac:(lia) eq_refl H F).
  - pose proof (div2_spec (S (S k)+9)). pose proof (div2_spec (k+9)).
    destruct m as [|m];[lia|].
    refine (append_digit _ _ _ _ _ 13 _ _ ltac:(lia) _ (IH k m ltac:(lia))).
    + rewrite p4_SS. lia.
    + change (exc 13) with (-1)%Z. cbn [Nat.even]. lia.
Qed.
(* At width k ≥ 8 the constant B only affects the last four
   hexadecimal digits. The term A·4^k lies wholly above them. *)
Lemma split13 A B e f b k m :
  pattern_excess 13 (A*p4 0) 4 e -> pattern_excess 13 (A*p4 1) 5 f -> pattern_excess 13 B 4 b ->
  (8<=k)%nat -> ((k+9)/2<=m)%nat ->
  pattern_excess 13 (B+A*p4 k) m ((if Nat.even k then e else f)+b)%Z.
Proof.
  intros E F (L & R & X) K M.
  pose proof (div2_spec (k+9)). pose proof (div2_spec (k-8+9)).
  destruct (high13 A _ _ E F (k-8) (m-4) ltac:(lia)) as (Y & Q & V).
  replace (Nat.even (k-8)) with (Nat.even k) in V
    by (replace k with ((k-8)+2*4)%nat at 1 by lia;rewrite Nat.even_add_mul_2;reflexivity).
  pose proof (Pat_app 13 (m-4) 4) as A'. rewrite Nat.sub_add in A' by lia.
  assert (P:p4 k=p4 (k-8)*p16 4) by (rewrite pow16_4,<-p4_add;f_equal;lia).
  exists (Y*p16 4+L). split.
  - rewrite A',P,<-Q,<-R. ring.
  - rewrite exc_16 by (pose proof (Pat_lt 13 4 ltac:(lia));lia). rewrite V,X. lia.
Qed.
Definition eAK (ka : nat) : Z :=
  match ka with 3%nat | 4%nat => 9 | 5%nat | 6%nat => 6 | 7%nat => 3 | _ => if Nat.even ka then 6 else 3 end.
Definition eBK (ka : nat) : Z := match ka with 3%nat | 4%nat => 4 | _ => 7 end.
Ltac check_pattern :=
  match goal with |- pattern_excess ?d ?C ?r _ => exists (Pat d r-C);split;vm_compute;reflexivity end.
Lemma famA k m : (3<=k)%nat -> ((k+9)/2<=m)%nat ->
  pattern_excess 13 (40368+13920*p4 k) m (eAK k).
Proof.
  intros K M. destruct (Nat.lt_ge_cases k 8) as [S|L].
  - eapply extend_pattern; [lia|reflexivity|exact M|].
    do 8 (destruct k as [|k];[first [lia|check_pattern]|]). lia.
  - pose proof (split13 13920 40368 3 0 3 k m ltac:(check_pattern) ltac:(check_pattern) ltac:(check_pattern) L M) as R.
    replace (eAK k) with (if Nat.even k then 6 else 3)%Z by (do 8 (destruct k;[lia|]);reflexivity).
    destruct (Nat.even k);exact R.
Qed.
Lemma famB k m b : (3<=k)%nat -> ((k+9)/2<=m)%nat -> (b<=1)%nat ->
  pattern_excess 13 (4036+N.of_nat b+1392*p4 k) m (eBK k+Z.of_nat b)%Z.
Proof.
  intros K M B. destruct (Nat.lt_ge_cases k 8) as [S|L].
  - eapply extend_pattern; [lia|reflexivity|exact M|].
    do 8 (destruct k as [|k];[first [lia|destruct b as [|[|b]];[check_pattern|check_pattern|lia]]|]). lia.
  - pose proof (split13 1392 (4036+N.of_nat b) 3 3 (4+Z.of_nat b) k m
      ltac:(check_pattern) ltac:(check_pattern) ltac:(destruct b as [|[|b]];[check_pattern|check_pattern|lia]) L M) as R.
    replace (eBK k) with 7%Z by (do 5 (destruct k;[lia|]);reflexivity).
    replace (7+Z.of_nat b)%Z with (3+(4+Z.of_nat b))%Z by lia.
    destruct (Nat.even k);exact R.
Qed.
(* For the repeated digit 1, subtracting 1+lK(k−1) turns the next
   appended digit into 11 when k increases by two. *)
Lemma high1 : forall k i, (3<=k)%nat -> (k/2+1<=i)%nat ->
  pattern_excess 1 (1+lK (k-1)) i (Z.of_nat k).
Proof.
  fix IH 1. intros [|[|k]] i K M; [lia|lia|].
  destruct (Nat.eq_dec k 1) as [->|E1]; [apply (extend_pattern 1 _ 2 _ _ ltac:(lia) eq_refl M);check_pattern|].
  destruct (Nat.eq_dec k 2) as [->|E2]; [apply (extend_pattern 1 _ 3 _ _ ltac:(lia) eq_refl M);check_pattern|].
  pose proof (div2_spec (S (S k))). pose proof (div2_spec k).
  destruct i as [|i];[lia|].
  refine (append_digit _ _ _ _ _ 11 _ _ ltac:(lia) _ (IH k i ltac:(lia) ltac:(lia))).
  - unfold lK. replace (S (S k)-1-1)%nat with (S (S (k-1-1))) by lia. rewrite !LpN_S. lia.
  - change (exc 11) with 1%Z. lia.
Qed.
(* A borrow b=1 contributes the leading digit 1. This is exactly
   one extra copy of the same digit, so use width i+b in both cases. *)
Lemma famC k i b : (3<=k)%nat -> (k/2+3<=i+b)%nat -> (b<=1)%nat ->
  exists H, N.of_nat b*p16 i+Pat 1 i=256*H+209+64*lK k /\
    exc H=(Z.of_nat k+2-Z.of_nat i-Z.of_nat b)%Z.
Proof.
  intros K M B.
  destruct (high1 k (i+b-2) K ltac:(lia)) as (H & E & X).
  pose proof (Pat_app 1 (i+b-2) 2) as P. rewrite Nat.sub_add in P by lia.
  change (p16 2) with 256 in P. change (Pat 1 2) with 17 in P.
  assert (L:lK k=4*lK (k-1)+1).
  { unfold lK. replace (k-1)%nat with (S (k-1-1)) at 1 by lia. apply LpN_S. }
  assert (R:Pat 1 (i+b) = N.of_nat b*p16 i+Pat 1 i).
  { rewrite Nat.add_comm,Pat_app. destruct b as [|[|b]];[reflexivity|reflexivity|lia]. }
  exists H. split;lia.
Qed.
Import lin3e35_hcr lin3e36_ar lin3e36_resK.
Lemma Pat_mul d k : Pat d k = d * Pat 1 k.
Proof. induction k as [|k IH]; [cbn; lia|]. cbn [Pat]. rewrite IH. lia. Qed.
Lemma p16_Pat k : p16 k = 15 * Pat 1 k + 1.
Proof. pose proof (Pat_eq 1 k). lia. Qed.
Definition nK (ka : nat) : nat := N.to_nat (23 * LpN (ka - 2) + 7).
Lemma Pb_nK ka : (2 <= ka)%nat -> PbK ka = (4 * nK ka)%nat.
Proof.
  intro H. unfold PbK, P0K, nK, lK. replace (ka - 1)%nat with (S (ka - 2)) by lia. rewrite LpN_S. lia.
Qed.
Lemma WK_nK ka : (2 <= ka)%nat -> WK ka = p16 (nK ka).
Proof.
  intro H. rewrite (Pb_nK ka H). replace 16 with (2 ^ 4) by reflexivity. rewrite <- N.pow_mul_r. f_equal. lia.
Qed.
Lemma p16_i0 ka : p16 (i0K ka) <= 256 * p4 ka.
Proof.
  unfold i0K. rewrite p16_add. change (p16 2) with 256. rewrite pow16_4.
  pose proof (div2_spec ka) as D.
  assert (M : p4 (2 * (ka / 2)) <= p4 ka) by (apply N.pow_le_mono_r; lia). lia.
Qed.
Definition eXK (ka : nat) : Z := Z.of_nat ka + 2 + eAK ka + eBK ka.
Theorem excX ka nn a X : (3 <= ka)%nat -> fitsK ka nn -> (a + 2 <= nn)%nat ->
  (15 * Z.of_N X + 30 * (29 * Z.of_N (GK ka (i0K ka + a)) + 2 * Z.of_N (dK ka) - 3 * Z.of_nat (P0K ka) - 11) + 13 =
   28 * (Z.of_N (WK ka) * Z.of_N (WK ka)))%Z ->
  exc X = (eXK ka - 2 * Z.of_nat (nK ka))%Z.
Proof.
  intros Hk [Hn1 Hfit] Ha HX.
  rewrite (Pb_nK ka ltac:(lia)) in Hfit.
  set (i := (i0K ka + a)%nat) in *. set (m := (nK ka - i)%nat).
  pose proof (div2_spec ka) as D2. pose proof (div2_spec (ka + 9)) as D9.
  assert (Hi0 : i0K ka = (ka / 2 + 2)%nat) by reflexivity.
  assert (Hm : ((ka + 9) / 2 <= m)%nat) by (unfold m, i; (clear - D9 Ha Hfit Hi0 Hk i;lia)).
  assert (Hnm : nK ka = (i + m)%nat) by (unfold m, i; lia).
  destruct (famA ka m Hk Hm) as (YA & EA & XA).
  set (o := Pat 1 i) in *. set (om := Pat 1 m) in *.
  pose proof (p16_Pat i) as EE. pose proof (p16_Pat m) as EM. fold o in EE. fold om in EM.
  pose proof (Pat_mul 13 m) as D13m. fold om in D13m. pose proof (Pat_mul 13 i) as D13i. fold o in D13i.
  pose proof (lK_4 ka ltac:(clear - Hk;lia)) as El.
  assert (EW : WK ka = p16 i * p16 m) by (rewrite (WK_nK ka ltac:(clear - Hk;lia)), Hnm, p16_add; reflexivity).
  assert (HBL : exists YB L4, (exc YB + exc L4 = eBK ka + Z.of_nat ka + 2 - Z.of_nat m - Z.of_nat i)%Z /\
                 YB < p16 m /\ L4 < p16 i /\
                 (Z.of_N (p16 i) * Z.of_N YB + Z.of_N L4 =
                  Z.of_N (p16 i) * (13 * Z.of_N om - 4036 - 1392 * (3 * Z.of_N (lK ka) + 1)) + Z.of_N o - 20 - 64 * Z.of_N (lK ka))%Z).
  { (* Exactly at a=0 one digit is borrowed from the preceding block.
       It adds one to the upper excess and subtracts one below it. *)
    set (b := if Nat.eqb a 0 then 1%nat else 0%nat).
    assert (B : (b<=1 /\ ka/2+3<=i+b /\ (b=1 -> i=i0K ka))%nat).
    { unfold b,i. destruct (Nat.eqb_spec a 0); lia. }
    destruct (famB ka m b Hk Hm (proj1 B)) as (YB & EB & XB).
    destruct (famC ka i b Hk (proj1 (proj2 B)) (proj1 B)) as (H & EH & XH). fold o in EH.
    exists YB, (256 * H + 189). split; [|split; [|split]].
    - replace (256 * H + 189) with (H * p16 2 + 189) by (change (p16 2) with 256; lia).
      rewrite exc_16 by (vm_compute; reflexivity). rewrite XB,XH. change (exc 189) with 0%Z. lia.
    - pose proof (Pat_lt 13 m ltac:(lia)). lia.
    - destruct (Nat.eq_dec b 1) as [E|E].
      + pose proof (p16_i0 ka) as Hp. rewrite <- (proj2 (proj2 B) E) in Hp.
        rewrite E in EH. clear - EE EH El Hp i o;lia.
      + replace b with 0%nat in EH by lia. rewrite N.mul_0_l in EH.
        pose proof (Pat_lt 1 i ltac:(lia)) as Lo. fold o in Lo. lia.
    - clear - D13m EB EH El i m o om b;nia. }
  destruct HBL as (YB & L4 & XBL & LB & LL & EBL).
  set (HL := 16 * Pat 13 (i - 1) + 9).
  assert (EHL : HL + 4 = 13 * o).
  { unfold HL. rewrite <- D13i. replace i with (S (i - 1)) at 2 by (clear - D2 EE EM EW HX Ha Hfit Hi0 Hk Hn1 Hnm i m o om;lia). cbn [Pat]. lia. }
  assert (XHL : exc HL = (1 - Z.of_nat i)%Z).
  { unfold HL. rewrite exc_16' by lia. rewrite (exc_Pat 13 (i - 1) ltac:(clear;lia)). change (exc 13) with (-1)%Z. change (exc 9) with 0%Z. clear - D2 D9 Hfit Hi0 Hk Hm Hn1 Hnm i m;lia. }
  assert (LA : YA < p16 m) by (pose proof (Pat_lt 13 m ltac:(clear;lia)); (clear - D13m D9 EA EE EHL EM El HL Hk Hm i m o om;lia)).
  assert (LH : HL < p16 i) by (clear - EE EHL HL i o;lia).
  set (X' := ((1 * p16 m + YA) * p16 i + HL) * WK ka + (YB * p16 i + L4)).
  assert (EX : X = X').
  { apply N2Z.inj. apply (Z.mul_reg_l _ _ 15 ltac:(lia)).
    rewrite (GKZ ka Hk), (dZ ka Hk) in HX. fold i in HX. unfold Ai in HX. rewrite (Pat_mul 3 i) in HX. fold o in HX.
    unfold Gz, dz, cz in HX.
    assert (ZP : Z.of_nat (P0K ka) = (23 * Z.of_N (lK ka) + 4)%Z) by (unfold P0K; lia).
    rewrite ZP in HX.
    unfold X'. rewrite EW in HX |- *.
    repeat (first [rewrite N2Z.inj_add in HX | rewrite N2Z.inj_mul in HX]). repeat (first [rewrite N2Z.inj_add | rewrite N2Z.inj_mul]).
    replace (Z.of_N YB * Z.of_N (p16 i))%Z with (Z.of_N (p16 i) * Z.of_N YB)%Z by ring.
    assert (ZA : Z.of_N YA = (13 * Z.of_N om - 40368 - 13920 * (3 * Z.of_N (lK ka) + 1))%Z) by (clear - D13m EA El m om;lia).
    assert (ZH : Z.of_N HL = (13 * Z.of_N o - 4)%Z) by (clear - EHL HL o;lia).
    assert (ZE : Z.of_N (p16 i) = (15 * Z.of_N o + 1)%Z) by (clear - EE i o;lia).
    assert (ZM : Z.of_N (p16 m) = (15 * Z.of_N om + 1)%Z) by (clear - EM m om;lia).
    rewrite EBL. rewrite ZA, ZH. rewrite ZE, ZM in HX |- *.
    change (Z.of_N 3) with 3%Z in HX. change (Z.of_N 1) with 1%Z.
    generalize dependent (Z.of_N X). generalize (Z.of_N o) (Z.of_N om) (Z.of_N (lK ka)). clear. intros zo zom zl x HX.
    match type of HX with (15 * x + ?R + 13 = ?T)%Z => assert (Ex : (15 * x = T - R - 13)%Z) by (clear - HX; lia) end.
    rewrite Ex. ring. }
  rewrite EX. unfold X'. rewrite (WK_nK ka ltac:(clear - Hk;lia)).
  assert (LW : YB * p16 i + L4 < p16 (nK ka)).
  { rewrite Hnm, p16_add.
    lia. }
  rewrite (exc_16 _ _ _ LW).
  rewrite (exc_16 _ HL i LH), (exc_16 1 YA m LA), (exc_16 YB L4 i LL).
  change (exc 1) with (-1)%Z. rewrite XA, XHL. unfold eXK. clear - Hnm XBL i m;lia.
Qed.
End lin3e89_dig.

Module lin3e89_arr.
Import lin3t_round lin3k_phi lin3b1_jump lin3r13_psi lin3r20_round lin3s7_blk lin3s7_cells lin3r20_jumpc lin3e0_fastphi lin3e15_psi lin3e16_child
 lin3e19_land lin3e19_can lin3e21_res lin3e21_chk lin3e21_reg lin3e22_climb lin3e35_kap lin3e35_cst lin3e35_hcr lin3e36_deb lin3e36_ar lin3e36_res
 lin3e36_resK lin3e89_dig lin3e89_cert.
Local Open Scope Z_scope.
Definition gZ (ka a : nat) : Z := Z.of_N (GK ka (i0K ka + a)).
Definition dZK (ka : nat) : Z := Z.of_N (dK ka).
Definition pZ (ka : nat) : Z := Z.of_nat (P0K ka).
Definition wZ (ka : nat) : Z := Z.of_N (WK ka).
Definition fZ (ka : nat) : Z := 4 * (wZ ka * wZ ka).
Definition KzK (ka a : nat) : Z := 29 * gZ ka a + 2 * dZK ka - 3 * pZ ka - 11.
Lemma fZ_pow ka : (3 <= ka)%nat -> fZ ka = 4 ^ Z.of_nat (P0K ka + 2).
Proof.
  intro Hk. unfold fZ, wZ. rewrite <- N2Z.inj_mul, <- (W_sq ka Hk), p4_Zr.
  replace (P0K ka + 2)%nat with (S (PbK ka)) by (unfold PbK; lia). rewrite pow4_SZ. reflexivity.
Qed.
Lemma pair_facts ka nn a : (3 <= ka)%nat -> fitsK ka nn -> (a + 2 <= nn)%nat ->
  let P := P0K ka in let d := dK ka in let G0 := G0K ka in let kc := kcK ka in
  3 * Z.of_nat (rk P d G0 a) = 2 * gZ ka a + kc + 2 * pZ ka + 2 /\
  3 * Z.of_nat (rk P d G0 (S a)) = 2 * (16 * gZ ka a + dZK ka) + kc + 2 * pZ ka + 2 /\
  2 * Z.of_nat (nk P d G0 a) = 3 * Z.of_nat (rk P d G0 a) - kpZ P kc /\
  2 * Z.of_nat (nk P d G0 (S a)) = 3 * Z.of_nat (rk P d G0 (S a)) - kpZ P kc /\
  cE (S P) (N.of_nat (rk P d G0 (S a))) = kc /\
  30 * KzK ka a + 13 <= 28 * (wZ ka * wZ ka) /\
  exists ct sf inc hf u,
    lin3m3_child.childChk P (N.of_nat (rk P d G0 (S a))) (N.of_nat (3 * rk P d G0 a + nk P d G0 a + 2)) ct =
      Some ((2 * P + 3)%nat, sf, 4%nat, inc, 4%nat) /\ (sf <= 2 * LpN (2 * P + 3))%N /\
    NF u /\ OSt (2 * P + 3) hf (u ++ [pC; pA; pC; pA; pDp]) sf.
Proof.
  intros Hk Hfit Ha P d G0 kc.
  pose proof (reservoir_ok ka nn Hk Hfit) as HB. fold P d G0 kc in HB.
  pose proof HB as ((Range & _ & _ & Hq5 & _) & HR).
  assert (Ha1 : (a <= nn - 1)%nat) by lia.
  destruct (res_pair _ _ _ _ _ _ _ _ HB a Ha1) as (C1 & C2 & Eo & Q0 & Q5 & HWn & _).
  pose proof (res_rho P _ d G0 nn Range kc a ltac:(lia) (HR a ltac:(lia))) as R1.
  pose proof (res_rho P _ d G0 nn Range kc (S a) ltac:(lia) (HR (S a) ltac:(lia))) as R2.
  pose proof (V0_K ka Hk) as EV. fold P in EV. rewrite EV in R1, R2.
  assert (Eg : forall k, gk d G0 k = GK ka (i0K ka + k)) by (intro k; unfold d, G0, G0K; apply (gk_GK ka Hk)).
  assert (EgS : Z.of_N (gk d G0 (S a)) = 16 * gZ ka a + dZK ka).
  { cbn [gk]. rewrite N2Z.inj_add, N2Z.inj_mul, Eg. reflexivity. }
  rewrite EgS in R2. rewrite Eg in R1. fold (gZ ka a) in R1. change (pZ ka) with (Z.of_nat P).
  split; [(clear - G0 Hk P R1 d kc; lia)|]. split; [(clear - G0 Hk P R2 d kc; lia)|].
  pose proof C1 as (_ & _ & En1 & _). pose proof C2 as (_ & _ & En2 & Ec2).
  split; [exact En1|]. split; [exact En2|]. split; [exact Ec2|].
  split.
  -
    pose proof (Qh_mono P d G0 (S a) (nn - 1) ltac:((clear - G0 Ha Hk P d; lia))) as QM.
    unfold Qh in QM, Hq5. rewrite EgS in QM.
    pose proof (CzZ ka Hk) as ECz. fold P in ECz. rewrite ECz in QM, Hq5. unfold Czz in *.
    pose proof (WWZ ka Hk) as EWW. fold P in EWW. rewrite EWW in QM, Hq5.
    pose proof (dZ ka Hk) as Ed. unfold dz in Ed. fold d in Ed.
    pose proof (lZ ka Hk) as Hl. pose proof (WuZ ka Hk) as HWu.
    unfold KzK, pZ, dZK, wZ. change (P0K ka) with P. change (dK ka) with d.
    assert (EPz : Z.of_nat P = 23 * Z.of_N (lK ka) + 4) by (unfold P, P0K; (clear; lia)).
    assert (HW : 16 * (3 * Z.of_N (lK ka) + 1) <= Z.of_N (WK ka)).
    { pose proof (W_sz ka Hk 0 ltac:(destruct Hfit as [_ F]; unfold i0K in F; (clear - Ed F G0 HWu Ha Hk Hl P d; lia))) as S0.
      change (16 ^ N.of_nat 0)%N with 1%N in S0. pose proof (uZ ka Hk) as Eu. (clear - Ed Eu G0 Hk Hl P S0 d; lia). }
    set (w := Z.of_N (WK ka)) in *. set (l := Z.of_N (lK ka)) in *. set (g := gZ ka a) in *.
    assert (Hg0 : 0 <= g) by (unfold g, gZ; (clear; lia)).
    assert (Hw2 : 1000 * w <= w * w) by (apply Z.mul_le_mono_nonneg_r; clear - Hl HW; lia).
    change (dZK ka) with (Z.of_N d) in QM. clear - QM Hq5 Ed Hl HW Hg0 Hw2 EPz. lia.
  - assert (HP2 : (2 <= P)%nat) by (pose proof (P0_ge ka Hk); unfold P; (clear - H; lia)).
    destruct (e19_certS P (c1Z P d kc) (kpZ P kc) kc _ _ _ _ _ _ _ _ HP2 (debB_K ka Hk)
                C1 C2 Eo Q0 Q5 HWn) as (ct & sf & inc & Hc & Hsf & hf & u & Hu & HO).
    pose proof (debc_K ka Hk) as Edb. fold P in Edb. rewrite Edb in Hc. exists ct, sf, inc, hf, u. split; [exact Hc|]. split; [exact Hsf|]. split; [exact Hu | exact HO].
Qed.
Definition sA45 (ka a : nat) : Z := 22 * (fZ ka * fZ ka) - 30 * (fZ ka * KzK ka a) + 75 * pZ ka + 8 + 15 * eXK ka.
Definition nA3 (ka a : nat) : Z := 57 * gZ ka a + 3 * dZK ka + 2 * fZ ka + 21 * pZ ka + 103 - 3 * eXK ka.
Definition qK (ka : nat) : nat := N.to_nat (46 * LpN (ka - 2) + 11).
Lemma P_qK ka : (3 <= ka)%nat -> P0K ka = (2 * qK ka + 5)%nat.
Proof. intro Hk. unfold P0K, qK, lK. replace (ka - 1)%nat with (S (ka - 2)) by lia. rewrite LpN_S. lia. Qed.
Lemma nq_P ka : (3 <= ka)%nat -> 2 * Z.of_nat (nK ka) + Z.of_nat (qK ka) = pZ ka - 2.
Proof. intro Hk. unfold pZ. rewrite (P_qK ka Hk). unfold nK, qK. lia. Qed.
Lemma fZ_ge ka : (3 <= ka)%nat -> 16 <= fZ ka.
Proof.
  intro Hk. rewrite (fZ_pow ka Hk), Nat2Z.inj_add, Z.pow_add_r by lia.
  pose proof (Z.pow_pos_nonneg 4 (Z.of_nat (P0K ka)) ltac:(lia) ltac:(lia)). change (4 ^ Z.of_nat 2) with 16. lia.
Qed.
Lemma W2_q ka : (3 <= ka)%nat -> wZ ka * wZ ka = 4096 * (15 * Z.of_N (Pat 1 (qK ka)) + 1).
Proof.
  intro Hk. unfold wZ. rewrite <- N2Z.inj_mul, <- (W_sq ka Hk). unfold PbK. rewrite (P_qK ka Hk).
  replace (S (2 * qK ka + 5)) with (6 + 2 * qK ka)%nat by lia. rewrite p4_add, <- pow16_4, p16_Pat. change (p4 6) with 4096%N. lia.
Qed.
Lemma ar_hv F K g dd p kc rka rkS nka psiO tw hv :
  3 * rka = 2 * g + kc + 2 * p + 2 -> 3 * rkS = 2 * (16 * g + dd) + kc + 2 * p + 2 ->
  2 * nka = 3 * rka - (3 * kc - 12 * (p + 1) - 28) -> K = 29 * g + 2 * dd - 3 * p - 11 ->
  15 * psiO = 22 * F ^ 2 - 120 * (p + 3) * (F + 1) - 127 - 30 * F * (3 * rkS - kc - (3 * rka + nka + 2)) - 15 * (4 - 4) ->
  psiO = tw - 4 * 1 + hv - (4 * (2 * p + 3) + 9) ->
  15 * (tw + hv) = 22 * (F * F) - 30 * (F * K) - 112.
Proof.
  intros R1 R2 N1 EK V1 Hpsi.
  assert (E : 3 * rkS - kc - (3 * rka + nka + 2) = K - 4 * p - 12) by lia.
  rewrite E in V1. subst psiO. clear - V1.
  replace (22 * F ^ 2 - 120 * (p + 3) * (F + 1) - 127 - 30 * F * (K - 4 * p - 12) - 15 * (4 - 4))
    with (22 * (F * F) - 30 * (F * K) - 120 * p - 487) in V1 by ring. lia.
Qed.
Lemma ar_psi F K g dd p kc rka rkS nka psiO :
  3 * rka = 2 * g + kc + 2 * p + 2 -> 3 * rkS = 2 * (16 * g + dd) + kc + 2 * p + 2 ->
  2 * nka = 3 * rka - (3 * kc - 12 * (p + 1) - 28) -> K = 29 * g + 2 * dd - 3 * p - 11 ->
  15 * psiO = 22 * F ^ 2 - 120 * (p + 3) * (F + 1) - 127 - 30 * F * (3 * rkS - kc - (3 * rka + nka + 2)) - 15 * (4 - 4) ->
  15 * psiO = 22 * (F * F) - 30 * (F * K) - 120 * p - 487.
Proof.
  intros R1 R2 N1 EK V1.
  assert (E : 3 * rkS - kc - (3 * rka + nka + 2) = K - 4 * p - 12) by lia.
  rewrite E in V1. rewrite V1. ring.
Qed.
Lemma ar_h0 F K tw ww : 30 * K + 13 <= 28 * ww -> F = 4 * ww -> 16 <= F -> tw + 4 <= F * F ->
  15 * (tw + 0) = 22 * (F * F) - 30 * (F * K) - 112 -> False.
Proof.
  intros HB EF HF TB E.
  assert (HFK : F * (30 * K + 13) <= F * (7 * F)) by (apply Z.mul_le_mono_nonneg_l; lia).
  replace (F * (30 * K + 13)) with (30 * (F * K) + 13 * F) in HFK by ring. replace (F * (7 * F)) with (7 * (F * F)) in HFK by ring.
  lia.
Qed.
Lemma ar_fin F K g dd p kc rka rkS nka nkS psiO tw sf sdu inc cO eX :
  3 * rka = 2 * g + kc + 2 * p + 2 -> 3 * rkS = 2 * (16 * g + dd) + kc + 2 * p + 2 ->
  2 * nka = 3 * rka - (3 * kc - 12 * (p + 1) - 28) -> 2 * nkS = 3 * rkS - (3 * kc - 12 * (p + 1) - 28) ->
  15 * (tw + F * F) = 22 * (F * F) - 30 * (F * K) - 112 ->
  psiO = tw - 4 * 1 + F * F - (4 * (2 * p + 3) + 9) -> psiO = 3 * sf - cO ->
  3 * sf = tw + sdu + F * F + 12 -> sdu = 3 * (2 * p - 2) + (eX - (p - 2)) ->
  3 * (inc + cO) = 3 * kc + 3 * (3 * rka + nka + 2) + 2 * F + 12 * p + 43 + 3 * 4 ->
  45 * sf = 22 * (F * F) - 30 * (F * K) + 75 * p + 8 + 15 * eX /\
  3 * (inc + 3 + nkS) = 57 * g + 3 * dd + 2 * F + 21 * p + 103 - 3 * eX.
Proof. intros. split; lia. Qed.
Theorem arr_cert ka nn a : (3 <= ka)%nat -> fitsK ka nn -> (a + 2 <= nn)%nat ->
  let P := P0K ka in let d := dK ka in let G0 := G0K ka in
  exists ct sf inc,
    lin3m3_child.childChk P (N.of_nat (rk P d G0 (S a))) (N.of_nat (3 * rk P d G0 a + nk P d G0 a + 2)) ct =
      Some ((2 * P + 3)%nat, sf, 4%nat, inc, 4%nat) /\ (sf <= 2 * LpN (2 * P + 3))%N /\
    45 * Z.of_N sf = sA45 ka a /\
    3 * (Z.of_N inc + 3 + Z.of_nat (nk P d G0 (S a))) = nA3 ka a /\
    15 * psi (FO (2 * P + 3) tE) sf = 22 * (fZ ka * fZ ka) - 30 * (fZ ka * KzK ka a) - 120 * pZ ka - 487.
Proof.
  intros Hk Hfit Ha P d G0.
  destruct (pair_facts ka nn a Hk Hfit Ha) as (R1 & R2 & N1 & N2 & Ec & HB & ct & sf & inc & hf & u & Hc & Hsf & Hu & HO).
  fold P d G0 in R1, R2, N1, N2, Ec, Hc, Hsf, HO.
  exists ct, sf, inc. split; [exact Hc|]. split; [exact Hsf|].
  destruct (child_value _ _ _ _ _ _ _ _ _ Hc Hsf) as (_ & V1 & V2).
  destruct (OSt_facts _ _ _ _ HO) as (_ & _ & _ & _ & _ & _ & Hpsi).
  destruct HO as (Hh & Hok & Hfz & Hlen & _ & _ & Es).
  rewrite psiE_cells, Ec in V1. rewrite Ec in V2.
  pose proof (psiO_cells (2 * P + 3) sf) as EcO.
  set (w := u ++ [pC; pA; pC; pA; pDp]) in *.
  assert (Enf : nfrz w = 1%N) by (unfold w; rewrite nfrz_app, (nfrz_NF u Hu); reflexivity).
  assert (ETv : Tv w = (1024 * Tv u + 1904)%N) by (unfold w; rewrite Tv_app; reflexivity).
  assert (EsD : sD w = (sD u + 10)%N) by (unfold w; rewrite sD_app; reflexivity).
  assert (Elu : length u = (2 * P - 2)%nat) by (unfold w in Hlen; rewrite length_app in Hlen; cbn [length] in Hlen; clear - Hlen; lia).
  pose proof (T_rel w) as TR. pose proof (Tv_bnd w) as TB. rewrite Hlen in TB.
  pose proof (fZ_pow ka Hk) as EF. fold P in EF. unfold FF in V1, V2. rewrite <- EF in V1, V2.
  assert (EFF : Z.of_N (4 ^ N.of_nat (S (2 * P + 3))) = fZ ka * fZ ka).
  { rewrite EF, <- Z.pow_add_r by (clear; lia). rewrite p4_Zr. f_equal. clear. lia. }
  pose proof (LpN_q (2 * P + 3)) as ELq.
  rewrite Enf in Hpsi. unfold hvO in Hpsi. unfold offO, lin3r20_jumpc.offR in Es. cbn [isOdd levF] in Es.
  set (kc := kcK ka) in *. unfold kpZ in N1, N2.
  assert (EgbZ : Z.of_N (N.of_nat (3 * rk P d G0 a + nk P d G0 a + 2)) =
                 3 * Z.of_nat (rk P d G0 a) + Z.of_nat (nk P d G0 a) + 2) by (clear; lia).
  rewrite EgbZ in V1, V2. rewrite nat_N_Z in V1.
  assert (EP' : Z.of_nat (2 * P + 3) = 2 * pZ ka + 3) by (unfold pZ; fold P; clear; lia).
  assert (EPz : Z.of_nat P = pZ ka) by reflexivity.
  assert (EPS : Z.of_nat (S P) = pZ ka + 1) by (unfold pZ; fold P; clear; lia).
  assert (EP2 : Z.of_nat (2 * P - 2) = 2 * pZ ka - 2) by (unfold pZ; fold P; pose proof (P_qK ka Hk) as EE; fold P in EE; clear - EE; lia).
  rewrite EPS in N1, N2. rewrite EPz in V1. rewrite EP' in Hpsi. rewrite EPz in V2.
  change (Z.of_nat 4) with 4 in V1, V2. change (Z.of_N 1) with 1 in Hpsi.
  set (F := fZ ka) in *. set (K := KzK ka a) in *.
  assert (EK : K = 29 * gZ ka a + 2 * dZK ka - 3 * pZ ka - 11) by reflexivity.
  pose proof (ar_hv _ _ _ _ _ _ _ _ _ _ _ _ R1 R2 N1 EK V1 Hpsi) as Ehv.
  pose proof (ar_psi _ _ _ _ _ _ _ _ _ _ R1 R2 N1 EK V1) as Epsi.
  assert (Eh0 : hf = 0%N).
  { destruct Hh as [E0|E1]; [exact E0|exfalso]. rewrite E1 in Ehv. change ((1 - 1) * _)%N with 0%N in Ehv. change (Z.of_N 0) with 0 in Ehv.
    assert (T2 : Z.of_N (Tv w) + 4 <= F * F) by (rewrite <- EFF; clear - TB; lia).
    exact (ar_h0 F K _ (wZ ka * wZ ka) HB eq_refl (fZ_ge ka Hk) T2 Ehv). }
  rewrite Eh0 in Ehv, Es, Hpsi. change (0 =? 1)%N with false in Es. cbv iota in Es.
  change (1 - 0)%N with 1%N in Ehv, Hpsi. rewrite N.mul_1_l, EFF in Ehv, Hpsi.
  set (q := qK ka). set (oq := Z.of_N (Pat 1 q)).
  pose proof (W2_q ka Hk) as EW2. fold q oq in EW2.
  assert (EFq : F = 16384 * (15 * oq + 1)) by (unfold F, fZ; rewrite EW2; ring).
  set (Xz := 28 * (4096 * oq + 273) + 1 - 2 * K).
  assert (E15X : 15 * Xz + 30 * K + 13 = 28 * (wZ ka * wZ ka)) by (unfold Xz; rewrite EW2; ring).
  assert (HX0 : 0 <= Xz) by (clear - E15X HB; lia).
  pose proof (excX ka nn a (Z.to_N Xz) Hk Hfit Ha) as EX. rewrite Z2N.id in EX by exact HX0.
  specialize (EX E15X). set (X := Z.to_N Xz) in *.
  assert (ETu : Tv u = (((X * 4 ^ N.of_nat 1 + 3) * 16 ^ N.of_nat q + Pat 7 q) * 4 ^ N.of_nat 1 + 0)%N).
  { apply N2Z.inj. apply (Z.mul_reg_l _ _ 15360 ltac:(clear; lia)).
    rewrite N2Z.inj_add, !N2Z.inj_mul, N2Z.inj_add, N2Z.inj_mul, N2Z.inj_add, N2Z.inj_mul.
    rewrite p16_Pat, (Pat_mul 7 q). rewrite !N2Z.inj_add, !N2Z.inj_mul. fold oq.
    unfold X. rewrite Z2N.id by exact HX0. change (Z.of_N (4 ^ N.of_nat 1)) with 4.
    change (Z.of_N 0) with 0. change (Z.of_N 3) with 3. change (Z.of_N 7) with 7. change (Z.of_N 15) with 15. change (Z.of_N 1) with 1.
    assert (E1 : 15360 * Z.of_N (Tv u) = 7 * (F * F) - 30 * (F * K) - 28672) by (clear - Ehv ETv; lia).
    rewrite E1, EFq. unfold Xz. ring. }
  assert (Exu : exc (Tv u) = eXK ka - 2 * Z.of_nat (nK ka) - Z.of_nat q).
  { rewrite ETu. rewrite exc_add by (vm_compute; reflexivity).
    rewrite exc_16 by (apply Pat_lt; clear; lia). rewrite exc_add by (vm_compute; reflexivity).
    rewrite EX, (exc_Pat 7 q ltac:(clear; lia)). change (exc 7) with (-1). change (exc 3) with 0. change (exc 0) with 0. ring. }
  pose proof (word_excess u Hu) as EsDu. rewrite Elu in EsDu.
  pose proof (nq_P ka Hk) as Enq. fold q in Enq.
  assert (E3s : 3 * Z.of_N sf = Z.of_N (Tv w) + Z.of_N (sD u) + F * F + 12) by (clear - Es TR EsD ELq EFF; lia).
  assert (Esdu : Z.of_N (sD u) = 3 * (2 * pZ ka - 2) + (eXK ka - (pZ ka - 2))) by (clear - EsDu Exu Enq EP2; lia).
  rewrite EcO in Hpsi.
  unfold sA45, nA3. fold F K.
  assert (Fin := ar_fin F K _ _ _ kc _ _ _ _ _ _ _ _ _ (cO (2 * P + 3) sf) _ R1 R2 N1 N2 Ehv Hpsi eq_refl E3s Esdu V2).
  destruct Fin as [F1 F2]. split; [exact F1|]. split; [exact F2 | exact Epsi].
Qed.
Lemma chunk_top ka nn a : (3 <= ka)%nat -> fitsK ka nn -> (a + 2 <= nn)%nat ->
  let P := P0K ka in let d := dK ka in let G0 := G0K ka in
  cE (S P) (N.of_nat (rk P d G0 a)) = kcK ka /\ (rk P d G0 a < Lp (S P))%nat.
Proof.
  intros Hk Hfit Ha P d G0.
  pose proof (reservoir_ok ka nn Hk Hfit) as HB. fold P d G0 in HB.
  destruct (res_pair _ _ _ _ _ _ _ _ HB a ltac:(lia)) as ((_ & Hr & _ & Ec) & _). split; [exact Ec | exact Hr].
Qed.
End lin3e89_arr.

Module lin3e196_entry.
Import Individual62 lin3r_rules lin3r_round lin3t_round lin3k_phi lin3d25_train lin3w_wipe lin3w_episodes lin3d26_debris lin3d26_walk lin3d27_death
 lin3d31_child lin3e13_turn lin3e21_pass lin3e21_res lin3e35_kap lin3e36_res lin3e78_old lin3e35_hcr lin3e19_can lin3r20_jumpc lin3d38_level0.
Local Open Scope nat_scope.
Definition fresh ka i := Bk (P0K ka) (dK ka) (GK ka 0) i.
Lemma birth ka i : rnd (snd (lin3e78_old.chk ka i)) = (fresh ka i,false,true).
Proof.
  unfold lin3e78_old.chk, fresh, Bk, Wk. cbn [snd].
  apply rnd_chW; [apply NF_lowW|unfold hk, lin3e19_can.hOf; match goal with |- N.to_nat (1 - ?x)%N <= _ => destruct x as [|[]]; repeat constructor end].
Qed.
Lemma thaw W B l n r : rnd W = (B,false,true) ->
  cfgR l n (chX W) ([S0]^^4 *> r) -[tm]->+ cfgR l (3+n) (chX B) r.
Proof.
  intro H. pose proof (bridge [] W tE (Forall_nil _) (or_introl eq_refl)) as T.
  rewrite H in T. cbn [app addLast] in T. exact (roundT_sound _ _ _ _ _ l n r T).
Qed.
Definition trainD p r := trainR (dgaps p ++ [6]) r.
Lemma open_gap p r : 1<=p ->
  rs (tl0 (fw (dstk (Mdeath p 2)) (repeat Tp 7))) r =
    [S0]^^4 *> [S0]^^(6 * Lp p - 4) *> trainD (p-1) r.
Proof.
  intro H. destruct p as [|p]; [lia|]. replace (S p-1) with p by lia.
  unfold fw, trainD. rewrite lin3s3_ret.returned_fw, Mdeath_cons.
  change (tl0 (repeat Tp 7)) with (repeat Tp 6).
  rewrite lin3w_episodes.rs_rep_nil, returned_gap, map_S_Mdeath.
  replace (S (3 + (3 * (2 * Lp (S p) - 2) + 2))) with (4 + (6 * Lp (S p) - 4)) by (pose proof (Lp_pos (S p)); lia).
  reflexivity.
Qed.
End lin3e196_entry.

Module lin3e196_balance.
Import Individual62 lin3k_phi lin3e21_pass lin3e21_res lin3e35_kap lin3e36_res lin3e78_old lin3e196_entry lin3e36_ar lin3s7_blk lin3e17_any
 lin3e21_reg.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma divisible ka i : (3 <= ka)%nat -> (i <= S (i0K ka))%nat ->
  ((Cn (P0K ka) - GK ka i) mod 4 = 0)%N.
Proof. exact (o_mod4 ka i). Qed.
Lemma normal_E w : NF w -> Ew w = Z.of_N (Tv w).
Proof.
  intros H. induction H as [|x v F _ IH]; [reflexivity|].
  change (edg x * 4 ^ Z.of_nat (S (length v)) + Ew v =
    Z.of_N (tdg x * 4 ^ N.of_nat (S (length v)) + Tv v)).
  rewrite N2Z.inj_add, N2Z.inj_mul, N2Z.inj_pow, nat_N_Z, IH.
  destruct x; try discriminate; reflexivity.
Qed.
Definition strength ka i :=
  4 * cz (Z.of_N (lK ka)) * Z.of_N (WK ka) * Z.of_N (16 ^ N.of_nat i) -
  4 * Z.of_N (WK ka) + 2 * Z.of_N (sO ka i) - 8.
Lemma fresh_E ka i : (3 <= ka)%nat -> (i <= S (i0K ka))%nat ->
  length (fresh ka i) = PbK ka /\ Ew (fresh ka i) = strength ka i.
Proof.
  intros H I.
  destruct (chunk_num (P0K ka) (Cn (P0K ka) - GK ka i)
    ltac:(unfold P0K; lia) (divisible ka i H I) (o_lt ka i H I))
    as (_ & F & L & T & _).
  unfold fresh, Bk, wk, hk, Yk. rewrite (gk_GK ka H 0 i). cbn [Nat.add].
  split; [exact L|]. rewrite normal_E by exact F.
  apply (f_equal Z.of_N) in T. rewrite !N2Z.inj_add, !N2Z.inj_mul, p4_Zr, (WWZ ka H), (o_YZ ka i H I) in T.
  unfold strength. lia.
Qed.
End lin3e196_balance.
